/*
 * lvplat_darwin.c - the native adapter (lvplat.c) on macOS.
 *
 * The Lean side (CODE/Vi/Sys.lean, CODE/Vi/G/Tty.lean) speaks the Linux x86-64
 * interface: its errno, signal and open(2) numbers, its baud codes and the
 * layout of its `struct termios`.  Linux builds compile lvplat.c alone; this
 * file is not part of them.  On macOS this file is compiled instead: it
 * includes lvplat.c unchanged and puts itself between lvplat.c and the C
 * library, so that the numbers are translated on their way in and out.  Like
 * lvplat.c it holds no editor semantics.
 *
 * How: after all system headers, function-like macros with the names of the
 * library functions redirect lvplat.c's calls to the wrappers below (a name
 * without a following parenthesis, as in `struct stat`, is not affected).
 * Inside this file, above the macros, the names mean the library's functions
 * and the constants the system's own values.
 */
#ifndef __APPLE__
#error "lvplat_darwin.c is for macOS; other systems compile lvplat.c"
#endif

#include <lean/lean.h>

#include <crt_externs.h>
#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <locale.h>
#include <poll.h>
#include <pthread.h>
#include <pwd.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/select.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>
#include <wchar.h>
#include <wctype.h>

#define LVD_LEN(a) (sizeof(a) / sizeof((a)[0]))

/* ------------------------------------------------------------------ */
/* errno                                                               */
/* ------------------------------------------------------------------ */

/* {macOS, Linux}.  1-34 are the same on both, except 11 (EDEADLK here, EAGAIN
   there).  A macOS value without a Linux one becomes 1000 + value: it equals no
   Linux number the editor tests for, and lv_strerror still finds its text. */
static const struct { int d, l; } lvd_errnos[] = {
	{EDEADLK, 35}, {EAGAIN, 11}, {EINPROGRESS, 115}, {EALREADY, 114},
	{ENOTSOCK, 88}, {EDESTADDRREQ, 89}, {EMSGSIZE, 90}, {EPROTOTYPE, 91},
	{ENOPROTOOPT, 92}, {EPROTONOSUPPORT, 93}, {ESOCKTNOSUPPORT, 94},
	{ENOTSUP, 95}, {EPFNOSUPPORT, 96}, {EAFNOSUPPORT, 97}, {EADDRINUSE, 98},
	{EADDRNOTAVAIL, 99}, {ENETDOWN, 100}, {ENETUNREACH, 101}, {ENETRESET, 102},
	{ECONNABORTED, 103}, {ECONNRESET, 104}, {ENOBUFS, 105}, {EISCONN, 106},
	{ENOTCONN, 107}, {ESHUTDOWN, 108}, {ETOOMANYREFS, 109}, {ETIMEDOUT, 110},
	{ECONNREFUSED, 111}, {ELOOP, 40}, {ENAMETOOLONG, 36}, {EHOSTDOWN, 112},
	{EHOSTUNREACH, 113}, {ENOTEMPTY, 39}, {EUSERS, 87}, {EDQUOT, 122},
	{ESTALE, 116}, {EREMOTE, 66}, {ENOLCK, 37}, {ENOSYS, 38}, {EOVERFLOW, 75},
	{ECANCELED, 125}, {EIDRM, 43}, {ENOMSG, 42}, {EILSEQ, 84}, {EBADMSG, 74},
	{EMULTIHOP, 72}, {ENODATA, 61}, {ENOLINK, 67}, {ENOSR, 63}, {ENOSTR, 60},
	{EPROTO, 71}, {ETIME, 62}, {EOPNOTSUPP, 95}, {ENOTRECOVERABLE, 131},
	{EOWNERDEAD, 130},
};

static int lvd_errno_to_linux(int e)
{
	for (size_t i = 0; i < LVD_LEN(lvd_errnos); i++)
		if (lvd_errnos[i].d == e)
			return lvd_errnos[i].l;
	return e <= 34 ? e : 1000 + e;
}

static int lvd_errno_to_darwin(int e)
{
	for (size_t i = 0; i < LVD_LEN(lvd_errnos); i++)
		if (lvd_errnos[i].l == e)
			return lvd_errnos[i].d;
	return e > 1000 ? e - 1000 : e;
}

static void lvd_fix_errno(void) { errno = lvd_errno_to_linux(errno); }

/* an int-valued call that sets errno when its result is negative */
#define LVD_CALL(call)                       \
	({                                   \
		__typeof__(call) r_ = (call); \
		if (r_ < 0)                  \
			lvd_fix_errno();     \
		r_;                          \
	})
/* a pointer-valued call that sets errno when its result is `bad` */
#define LVD_PTR(call, bad)                   \
	({                                   \
		__typeof__(call) r_ = (call); \
		if (r_ == (bad))             \
			lvd_fix_errno();     \
		r_;                          \
	})

static int lvd_isatty(int fd)
{
	int r = isatty(fd);
	if (!r)
		lvd_fix_errno();
	return r;
}

static const char *lvd_strerror(int e) { return strerror(lvd_errno_to_darwin(e)); }

/* ------------------------------------------------------------------ */
/* files                                                               */
/* ------------------------------------------------------------------ */

#define LVD_L_O_CLOEXEC 02000000

/* flags: Linux x86-64 numbers */
static int lvd_open(const char *path, int flags, ...)
{
	static const struct { int l, d; } map[] = {
		{0100, O_CREAT}, {0200, O_EXCL}, {0400, O_NOCTTY}, {01000, O_TRUNC},
		{02000, O_APPEND}, {04000, O_NONBLOCK}, {0200000, O_DIRECTORY},
		{0400000, O_NOFOLLOW}, {LVD_L_O_CLOEXEC, O_CLOEXEC},
	};
	int mode = 0, f = flags & 3;	/* O_RDONLY, O_WRONLY, O_RDWR: the same */
	if (flags & 0100) {
		va_list ap;
		va_start(ap, flags);
		mode = va_arg(ap, int);
		va_end(ap);
	}
	for (size_t i = 0; i < LVD_LEN(map); i++)
		if (flags & map[i].l)
			f |= map[i].d;
	return LVD_CALL(open(path, f, mode));
}

/*
 * poll(2) for one descriptor and POLLIN.  macOS's poll does not support
 * terminals on every system version (poll(2), BUGS), select does.
 */
static int lvd_poll(struct pollfd *p, nfds_t n, int timeout_ms)
{
	if (n != 1 || p->fd < 0 || p->fd >= FD_SETSIZE)
		return LVD_CALL(poll(p, n, timeout_ms));
	fd_set in;
	struct timeval tv = {timeout_ms / 1000, (timeout_ms % 1000) * 1000};
	FD_ZERO(&in);
	FD_SET(p->fd, &in);
	int r = LVD_CALL(select(p->fd + 1, &in, NULL, NULL, timeout_ms < 0 ? NULL : &tv));
	p->revents = r > 0 ? POLLIN : 0;
	return r;
}

/* ------------------------------------------------------------------ */
/* signals                                                             */
/* ------------------------------------------------------------------ */

/* {macOS, Linux} where they differ.  macOS has no SIGSTKFLT and SIGPWR, Linux
   no SIGEMT and SIGINFO (62 and 63 stand for these). */
static const struct { int d, l; } lvd_signals[] = {
	{SIGBUS, 7}, {SIGUSR1, 10}, {SIGUSR2, 12}, {SIGCHLD, 17}, {SIGCONT, 18},
	{SIGSTOP, 19}, {SIGTSTP, 20}, {SIGURG, 23}, {SIGIO, 29}, {SIGSYS, 31},
	{SIGEMT, 62}, {SIGINFO, 63},
};

static int lvd_sig_to_linux(int s)
{
	for (size_t i = 0; i < LVD_LEN(lvd_signals); i++)
		if (lvd_signals[i].d == s)
			return lvd_signals[i].l;
	return s;
}

/* -1 (an invalid signal, EINVAL) when macOS has none of this number */
static int lvd_sig_to_darwin(int s)
{
	for (size_t i = 0; i < LVD_LEN(lvd_signals); i++)
		if (lvd_signals[i].l == s)
			return lvd_signals[i].d;
	return s == 16 || s == 30 || s >= NSIG ? -1 : s;
}

static void lv_handler(int sig);	/* lvplat.c's; takes a Linux number */
static void lvd_handler(int sig) { lv_handler(lvd_sig_to_linux(sig)); }

static int lvd_sigaction(int sig, const struct sigaction *sa, struct sigaction *old)
{
	struct sigaction mine;
	if (sa && sa->sa_handler == lv_handler) {
		mine = *sa;
		mine.sa_handler = lvd_handler;
		sa = &mine;
	}
	return LVD_CALL(sigaction(lvd_sig_to_darwin(sig), sa, old));
}

static int lvd_sigaddset(sigset_t *s, int sig)
{
	int d = lvd_sig_to_darwin(sig);
	return d <= 0 ? -1 : sigaddset(s, d);
}

static int lvd_kill(pid_t pid, int sig) { return LVD_CALL(kill(pid, lvd_sig_to_darwin(sig))); }
static int lvd_pthread_kill(pthread_t t, int sig) { return pthread_kill(t, lvd_sig_to_darwin(sig)); }

/* the signal number inside a wait status (the rest of its layout is the same) */
static void lvd_fix_status(int *st)
{
	if (WIFSTOPPED(*st))
		*st = (lvd_sig_to_linux(WSTOPSIG(*st)) << 8) | 0177;
	else if (WIFSIGNALED(*st))
		*st = (*st & ~0177) | lvd_sig_to_linux(WTERMSIG(*st));
}

static pid_t lvd_waitpid(pid_t pid, int *st, int options)
{
	pid_t r = LVD_CALL(waitpid(pid, st, options));	/* WNOHANG, WUNTRACED: the same */
	if (r > 0)
		lvd_fix_status(st);
	return r;
}

/* ------------------------------------------------------------------ */
/* terminal                                                            */
/* ------------------------------------------------------------------ */

/* glibc's x86-64 `struct termios`, 60 bytes: the image the Lean side edits.
   The speeds hold macOS's values (bits per second). */
struct lvd_termios {
	uint32_t c_iflag, c_oflag, c_cflag, c_lflag;
	uint8_t c_line;
	uint8_t c_cc[32];
	uint32_t c_ispeed, c_ospeed;
};
_Static_assert(sizeof(struct lvd_termios) == 60, "the size of glibc's struct termios");

struct lvd_bit { uint32_t l; tcflag_t d; };
static const struct lvd_bit lvd_iflag[] = {
	{01, IGNBRK}, {02, BRKINT}, {04, IGNPAR}, {010, PARMRK}, {020, INPCK},
	{040, ISTRIP}, {0100, INLCR}, {0200, IGNCR}, {0400, ICRNL}, {02000, IXON},
	{04000, IXANY}, {010000, IXOFF}, {020000, IMAXBEL}, {040000, IUTF8},
};
static const struct lvd_bit lvd_oflag[] = {
	{01, OPOST}, {04, ONLCR}, {010, OCRNL}, {020, ONOCR}, {040, ONLRET},
	{0100, OFILL}, {0200, OFDEL}, {014000, OXTABS},
};
static const struct lvd_bit lvd_cflag[] = {
	{020, CS6}, {040, CS7}, {0100, CSTOPB}, {0200, CREAD}, {0400, PARENB},
	{01000, PARODD}, {02000, HUPCL}, {04000, CLOCAL}, {020000000000, CRTSCTS},
};
static const struct lvd_bit lvd_lflag[] = {
	{01, ISIG}, {02, ICANON}, {010, ECHO}, {020, ECHOE}, {040, ECHOK},
	{0100, ECHONL}, {0200, NOFLSH}, {0400, TOSTOP}, {01000, ECHOCTL},
	{02000, ECHOPRT}, {04000, ECHOKE}, {010000, FLUSHO}, {040000, PENDIN},
	{0100000, IEXTEN}, {0200000, EXTPROC},
};
/* control characters: {Linux index, macOS index}.  17 and 18 are unused on
   Linux: they carry the two that only macOS has through the editor. */
#define LVD_VSUSP 10
#define LVD_VREPRINT 12
#define LVD_VDSUSP 17
#define LVD_VSTATUS 18
static const struct { int l, d; } lvd_cc[] = {
	{0, VINTR}, {1, VQUIT}, {2, VERASE}, {3, VKILL}, {4, VEOF}, {8, VSTART},
	{9, VSTOP}, {LVD_VSUSP, VSUSP}, {11, VEOL}, {LVD_VREPRINT, VREPRINT},
	{13, VDISCARD}, {14, VWERASE}, {15, VLNEXT}, {16, VEOL2},
	{LVD_VDSUSP, VDSUSP}, {LVD_VSTATUS, VSTATUS},
};

static uint32_t lvd_bits_to_linux(const struct lvd_bit *m, size_t n, tcflag_t d)
{
	uint32_t l = 0;
	for (size_t i = 0; i < n; i++)
		if ((d & m[i].d) == m[i].d)
			l |= m[i].l;
	return l;
}

/* the bits of `m` as in `l`, every other bit as in `now` */
static tcflag_t lvd_bits_to_darwin(const struct lvd_bit *m, size_t n, uint32_t l, tcflag_t now)
{
	for (size_t i = 0; i < n; i++)
		if ((l & m[i].l) == m[i].l)
			now |= m[i].d;
		else
			now &= ~m[i].d;
	return now;
}
#define LVD_TO_LINUX(m, d) lvd_bits_to_linux(m, LVD_LEN(m), d)
#define LVD_TO_DARWIN(m, l, now) lvd_bits_to_darwin(m, LVD_LEN(m), l, now)

/* "no character": 0 on Linux, 0377 on macOS */
static uint8_t lvd_cc_swap(uint8_t c, uint8_t from, uint8_t to) { return c == from ? to : c; }

static int lvd_tcgetattr(int fd, struct lvd_termios *l)
{
	struct termios d;
	int r = LVD_CALL(tcgetattr(fd, &d));
	if (r < 0)
		return r;
	memset(l, 0, sizeof *l);
	l->c_iflag = LVD_TO_LINUX(lvd_iflag, d.c_iflag);
	l->c_oflag = LVD_TO_LINUX(lvd_oflag, d.c_oflag);
	l->c_cflag = LVD_TO_LINUX(lvd_cflag, d.c_cflag);
	l->c_lflag = LVD_TO_LINUX(lvd_lflag, d.c_lflag);
	for (size_t i = 0; i < LVD_LEN(lvd_cc); i++)
		l->c_cc[lvd_cc[i].l] = lvd_cc_swap(d.c_cc[lvd_cc[i].d], _POSIX_VDISABLE, 0);
	l->c_cc[5] = d.c_cc[VTIME];
	l->c_cc[6] = d.c_cc[VMIN];
	l->c_ispeed = (uint32_t)cfgetispeed(&d);
	l->c_ospeed = (uint32_t)cfgetospeed(&d);
	return 0;
}

static int lvd_tcsetattr(int fd, int when, const struct lvd_termios *l)
{
	struct termios d;	/* what Linux has no bit for stays as it is */
	int r = LVD_CALL(tcgetattr(fd, &d));
	if (r < 0)
		return r;
	d.c_iflag = LVD_TO_DARWIN(lvd_iflag, l->c_iflag, d.c_iflag);
	d.c_oflag = LVD_TO_DARWIN(lvd_oflag, l->c_oflag, d.c_oflag);
	d.c_cflag = LVD_TO_DARWIN(lvd_cflag, l->c_cflag, d.c_cflag);
	d.c_lflag = LVD_TO_DARWIN(lvd_lflag, l->c_lflag, d.c_lflag);
	for (size_t i = 0; i < LVD_LEN(lvd_cc); i++)
		d.c_cc[lvd_cc[i].d] = lvd_cc_swap(l->c_cc[lvd_cc[i].l], 0, _POSIX_VDISABLE);
	/* In visual mode the editor switches off the special characters it wants
	   to read itself.  It does not know ^Y (delayed suspend), ^T (status) and ^O
	   (discard output), which only macOS acts on: they go with the suspend and
	   reprint characters. */
	if (l->c_cc[LVD_VSUSP] == 0 && l->c_cc[LVD_VREPRINT] == 0)
		d.c_cc[VDSUSP] = d.c_cc[VSTATUS] = d.c_cc[VDISCARD] = _POSIX_VDISABLE;
	d.c_cc[VTIME] = l->c_cc[5];
	d.c_cc[VMIN] = l->c_cc[6];
	cfsetispeed(&d, l->c_ispeed);
	cfsetospeed(&d, l->c_ospeed);
	return LVD_CALL(tcsetattr(fd, when, &d));	/* TCSANOW, TCSADRAIN, TCSAFLUSH: the same */
}

/* Linux's baud codes */
static const struct { uint32_t code, bps; } lvd_baud[] = {
	{0, 0}, {1, 50}, {2, 75}, {3, 110}, {4, 134}, {5, 150}, {6, 200},
	{7, 300}, {8, 600}, {9, 1200}, {10, 1800}, {11, 2400}, {12, 4800},
	{13, 9600}, {14, 19200}, {15, 38400}, {010001, 57600},
	{010002, 115200}, {010003, 230400},
};

/* the highest code that is not above the speed */
static uint32_t lvd_cfgetospeed(const struct lvd_termios *l)
{
	uint32_t code = 0;
	for (size_t i = 0; i < LVD_LEN(lvd_baud) && lvd_baud[i].bps <= l->c_ospeed; i++)
		code = lvd_baud[i].code;
	return code;
}

/* lvplat.c asks only for _PC_VDISABLE.  glibc answers 0 for every descriptor;
   the translation above turns that into macOS's value. */
static long lvd_fpathconf(int fd, int name)
{
	(void)fd;
	(void)name;
	return 0;
}

extern int tgetent(char *, const char *);
static int lvd_tgetent(char *buf, const char *name)
{
	int before = errno;	/* lvplat.c's sentinel, kept if nothing is stored */
	int r = tgetent(buf, name);
	if (errno != before)
		lvd_fix_errno();
	return r;
}

/* ------------------------------------------------------------------ */
/* locale                                                              */
/* ------------------------------------------------------------------ */

/* glibc's mbtowc stores nothing for an incomplete sequence, macOS's EILSEQ */
static int lvd_mbtowc(wchar_t *wc, const char *s, size_t n)
{
	mbstate_t st;
	if (s == NULL)
		return 0;	/* UTF-8 and the single-byte locales have no shift states */
	memset(&st, 0, sizeof st);
	int before = errno;
	size_t r = mbrtowc(wc, s, n, &st);
	if (r == (size_t)-2)
		errno = before;
	else if (r == (size_t)-1)
		lvd_fix_errno();
	return r == (size_t)-1 || r == (size_t)-2 ? -1 : (int)r;
}

static char *lvd_ctime(const time_t *t)
{
	int before = errno;
	char *s = ctime(t);
	if (errno != before)
		lvd_fix_errno();
	return s;
}

/* In a UTF-8 locale a byte above 0177 is no character of its own.  glibc's
   <ctype.h> says so; macOS's classifies it as the Latin-1 character. */
static int lvd_byte(int c) { return c < 0200 || (c < 0400 && MB_CUR_MAX == 1); }
#define LVD_CLASS(f) \
	static int lvd_##f(int c) { return lvd_byte(c) && (f)(c); }
LVD_CLASS(isprint)
LVD_CLASS(isalpha)
LVD_CLASS(isalnum)
LVD_CLASS(isdigit)
LVD_CLASS(isspace)
LVD_CLASS(isupper)
LVD_CLASS(islower)
LVD_CLASS(ispunct)
LVD_CLASS(iscntrl)
LVD_CLASS(isgraph)
LVD_CLASS(isxdigit)
LVD_CLASS(isblank)
static int lvd_toupper(int c) { return lvd_byte(c) ? (toupper)(c) : c; }
static int lvd_tolower(int c) { return lvd_byte(c) ? (tolower)(c) : c; }

/* ------------------------------------------------------------------ */
/* lvplat.c, with the library functions replaced by the wrappers       */
/* ------------------------------------------------------------------ */

#undef O_CLOEXEC
#define O_CLOEXEC LVD_L_O_CLOEXEC
#undef EILSEQ
#define EILSEQ 84
#define st_mtim st_mtimespec
#define termios lvd_termios

#define open(...) lvd_open(__VA_ARGS__)
#define close(a) LVD_CALL(close(a))
#define read(a, b, c) LVD_CALL(read(a, b, c))
#define write(a, b, c) LVD_CALL(write(a, b, c))
#define pread(a, b, c, d) LVD_CALL(pread(a, b, c, d))
#define pwrite(a, b, c, d) LVD_CALL(pwrite(a, b, c, d))
#define lseek(a, b, c) LVD_CALL(lseek(a, b, c))
#define stat(a, b) LVD_CALL(stat(a, b))
#define lstat(a, b) LVD_CALL(lstat(a, b))
#define fstat(a, b) LVD_CALL(fstat(a, b))
#define unlink(a) LVD_CALL(unlink(a))
#define chdir(a) LVD_CALL(chdir(a))
#define rmdir(a) LVD_CALL(rmdir(a))
#define chmod(a, b) LVD_CALL(chmod(a, b))
#define mkdir(a, b) LVD_CALL(mkdir(a, b))
#define access(a, b) LVD_CALL(access(a, b))
#define link(a, b) LVD_CALL(link(a, b))
#define rename(a, b) LVD_CALL(rename(a, b))
#define chown(a, b, c) LVD_CALL(chown(a, b, c))
#define getcwd(a, b) LVD_PTR(getcwd(a, b), NULL)
#define opendir(a) LVD_PTR(opendir(a), NULL)
#define fsync(a) LVD_CALL(fsync(a))
#define dup(a) LVD_CALL(dup(a))
#define dup2(a, b) LVD_CALL(dup2(a, b))
#define pipe(a) LVD_CALL(pipe(a))
#define fcntl(a, b) LVD_CALL(fcntl(a, b))
#define isatty(a) lvd_isatty(a)
#define ttyname_r(a, b, c) lvd_errno_to_linux(ttyname_r(a, b, c))
#define poll(a, b, c) lvd_poll(a, b, c)
#define setenv(a, b, c) LVD_CALL(setenv(a, b, c))
#define nanosleep(a, b) LVD_CALL(nanosleep(a, b))
#define fork() LVD_CALL(fork())
#define execv(a, b) LVD_CALL(execv(a, b))
#define wait(a) lvd_waitpid(-1, a, 0)
#define waitpid(a, b, c) lvd_waitpid(a, b, c)
#define kill(a, b) lvd_kill(a, b)
#define pthread_kill(a, b) lvd_pthread_kill(a, b)
#define sigaction(a, b, c) lvd_sigaction(a, b, c)
#undef sigaddset
#define sigaddset(a, b) lvd_sigaddset(a, b)
#define setuid(a) LVD_CALL(setuid(a))
#define getsid(a) LVD_CALL(getsid(a))
#define getpgid(a) LVD_CALL(getpgid(a))
#define setpgid(a, b) LVD_CALL(setpgid(a, b))
#define tcgetpgrp(a) LVD_CALL(tcgetpgrp(a))
#define tcsetpgrp(a, b) LVD_CALL(tcsetpgrp(a, b))
#define tcgetattr(a, b) lvd_tcgetattr(a, b)
#define tcsetattr(a, b, c) lvd_tcsetattr(a, b, c)
#define cfgetospeed(a) lvd_cfgetospeed(a)
#define ioctl(a, b, c) LVD_CALL(ioctl(a, b, c))
#define fpathconf(a, b) lvd_fpathconf(a, b)
#define tgetent(a, b) lvd_tgetent(a, b)
#define mmap(a, b, c, d, e, f) LVD_PTR(mmap(a, b, c, d, e, f), MAP_FAILED)
#undef strerror
#define strerror(a) lvd_strerror(a)
#define ctime(a) lvd_ctime(a)
#define mbtowc(a, b, c) lvd_mbtowc(a, b, c)
#undef isprint
#undef isalpha
#undef isalnum
#undef isdigit
#undef isspace
#undef isupper
#undef islower
#undef ispunct
#undef iscntrl
#undef isgraph
#undef isxdigit
#undef isblank
#undef toupper
#undef tolower
#define isprint(c) lvd_isprint(c)
#define isalpha(c) lvd_isalpha(c)
#define isalnum(c) lvd_isalnum(c)
#define isdigit(c) lvd_isdigit(c)
#define isspace(c) lvd_isspace(c)
#define isupper(c) lvd_isupper(c)
#define islower(c) lvd_islower(c)
#define ispunct(c) lvd_ispunct(c)
#define iscntrl(c) lvd_iscntrl(c)
#define isgraph(c) lvd_isgraph(c)
#define isxdigit(c) lvd_isxdigit(c)
#define isblank(c) lvd_isblank(c)
#define toupper(c) lvd_toupper(c)
#define tolower(c) lvd_tolower(c)

/* lvplat.c reads the arguments from /proc, which macOS does not have */
#define lv_argv lv_argv_proc
#include "lvplat.c"
#undef lv_argv

/* raw argv (including argv[0]) */
LEAN_EXPORT lean_obj_res lv_argv(void)
{
	lean_object *arr = lean_mk_empty_array();
	char **av = *_NSGetArgv();
	for (int i = 0, n = *_NSGetArgc(); i < n; i++)
		arr = lean_array_push(arr, mk_bytes(av[i], strlen(av[i])));
	return io_ok(arr);
}
