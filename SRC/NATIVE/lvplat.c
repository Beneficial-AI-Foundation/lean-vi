/*
 * lvplat.c - narrow native operating-system adapter for the Lean vi/ex
 * candidate.
 *
 * This file contains NO editor semantics.  It exposes thin wrappers around
 * POSIX system calls, termios, signals, process control, the terminal
 * capability library (libtinfo termcap-emulation entry points) and libc
 * locale primitives.  Every wrapper reports failure as a negative errno
 * value so the Lean side can represent explicit I/O outcomes.
 *
 * Ownership rules:
 *   - arguments typed b_lean_obj_arg are borrowed (the Lean declarations use
 *     `@&`); nothing here retains a Lean object after returning;
 *   - returned objects are freshly allocated and owned by the caller;
 *   - signal handlers are async-signal-safe: they only set sig_atomic_t
 *     flags (and forward the signal to the main thread); they never call
 *     into the Lean runtime.
 */
#define _GNU_SOURCE
#include <lean/lean.h>

#include <errno.h>
#include <fcntl.h>
#include <sys/resource.h>
#include <limits.h>
#include <locale.h>
#include <poll.h>
#include <pthread.h>
#include <pwd.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>
#include <wchar.h>
#include <wctype.h>
#include <ctype.h>

/* libtinfo termcap-emulation interface (declared here to avoid <term.h>). */
extern int tgetent(char *, const char *);
extern int tgetflag(const char *);
extern int tgetnum(const char *);
extern char *tgetstr(const char *, char **);
extern char *tgoto(const char *, int, int);
extern int tputs(const char *, int, int (*)(int));
extern short ospeed;
extern char PC;

/* ------------------------------------------------------------------ */
/* helpers                                                             */
/* ------------------------------------------------------------------ */

static inline lean_obj_res io_ok(lean_obj_arg v) { return lean_io_result_mk_ok(v); }
static inline lean_obj_res io_i32(int32_t v) { return io_ok(lean_box_uint32((uint32_t)v)); }
static inline int32_t rc_of(long r) { return r < 0 ? -(int32_t)errno : (int32_t)r; }

static lean_obj_res mk_bytes(const void *p, size_t n)
{
	lean_object *o = lean_alloc_sarray(1, n, n);
	if (n)
		memcpy(lean_sarray_cptr(o), p, n);
	return o;
}

/* Prod Int32 α */
static lean_obj_res mk_pair_i32(int32_t rc, lean_obj_arg b)
{
	lean_object *o = lean_alloc_ctor(0, 2, 0);
	lean_ctor_set(o, 0, lean_box_uint32((uint32_t)rc));
	lean_ctor_set(o, 1, b);
	return o;
}

/* NUL-terminated copy of a ByteArray (paths may be arbitrary bytes). */
static char *cstr_of(b_lean_obj_arg ba)
{
	size_t n = lean_sarray_size(ba);
	char *s = malloc(n + 1);
	if (!s)
		abort();
	memcpy(s, lean_sarray_cptr(ba), n);
	s[n] = 0;
	return s;
}

/* ------------------------------------------------------------------ */
/* files                                                               */
/* ------------------------------------------------------------------ */

LEAN_EXPORT lean_obj_res lv_open(b_lean_obj_arg path, uint32_t flags, uint32_t mode)
{
	char *p = cstr_of(path);
	int r = open(p, (int)flags, (mode_t)mode);
	int32_t rc = rc_of(r);
	free(p);
	return io_i32(rc);
}

LEAN_EXPORT lean_obj_res lv_close(uint32_t fd) { return io_i32(rc_of(close((int)fd))); }

/* read up to n bytes; (rc, data): rc = count, 0 at EOF, -errno on error */
LEAN_EXPORT lean_obj_res lv_read(uint32_t fd, size_t n)
{
	lean_object *o = lean_alloc_sarray(1, 0, n ? n : 1);
	ssize_t r = read((int)fd, lean_sarray_cptr(o), n);
	int32_t rc = rc_of(r);
	lean_sarray_set_size(o, r > 0 ? (size_t)r : 0);
	return io_ok(mk_pair_i32(rc, o));
}

/* write len bytes starting at off; returns count or -errno */
LEAN_EXPORT lean_obj_res lv_write(uint32_t fd, b_lean_obj_arg data, size_t off, size_t len)
{
	size_t sz = lean_sarray_size(data);
	if (off > sz)
		off = sz;
	if (len > sz - off)
		len = sz - off;
	ssize_t r = write((int)fd, lean_sarray_cptr(data) + off, len);
	return io_i32(rc_of(r));
}

/* pread up to n bytes at file offset pos; (rc, data) like lv_read.  Used only by the
   filter-writer child (see Vi.ExTemp.blkio): positional i/o does not move the file offset the
   child shares with the editor. */
LEAN_EXPORT lean_obj_res lv_pread(uint32_t fd, size_t n, int64_t pos)
{
	lean_object *o = lean_alloc_sarray(1, 0, n ? n : 1);
	ssize_t r = pread((int)fd, lean_sarray_cptr(o), n, (off_t)pos);
	int32_t rc = rc_of(r);
	lean_sarray_set_size(o, r > 0 ? (size_t)r : 0);
	return io_ok(mk_pair_i32(rc, o));
}

/* pwrite len bytes of data (from its start) at file offset pos; count or -errno */
LEAN_EXPORT lean_obj_res lv_pwrite(uint32_t fd, b_lean_obj_arg data, size_t len, int64_t pos)
{
	size_t sz = lean_sarray_size(data);
	if (len > sz)
		len = sz;
	ssize_t r = pwrite((int)fd, lean_sarray_cptr(data), len, (off_t)pos);
	return io_i32(rc_of(r));
}

LEAN_EXPORT lean_obj_res lv_lseek(uint32_t fd, int64_t off, uint32_t whence)
{
	off_t r = lseek((int)fd, (off_t)off, (int)whence);
	int64_t v = r < 0 ? -(int64_t)errno : (int64_t)r;
	return io_ok(lean_box_uint64((uint64_t)v));
}

static lean_obj_res stat_result(int r, const struct stat *st)
{
	lean_object *a = lean_alloc_array(14, 14);
	uint64_t v[14];
	memset(v, 0, sizeof v);
	if (r == 0) {
		v[0] = st->st_dev;
		v[1] = st->st_ino;
		v[2] = st->st_mode;
		v[3] = st->st_nlink;
		v[4] = st->st_uid;
		v[5] = st->st_gid;
		v[6] = st->st_rdev;
		v[7] = (uint64_t)st->st_size;
		v[8] = (uint64_t)st->st_blksize;
		v[9] = (uint64_t)st->st_blocks;
		v[10] = (uint64_t)st->st_atime;
		v[11] = (uint64_t)st->st_mtime;
		v[12] = (uint64_t)st->st_ctime;
		v[13] = (uint64_t)st->st_mtim.tv_nsec;
	}
	for (int i = 0; i < 14; i++)
		lean_array_set_core(a, i, lean_uint64_to_nat(v[i]));
	return io_ok(mk_pair_i32(rc_of(r), a));
}

LEAN_EXPORT lean_obj_res lv_stat(b_lean_obj_arg path)
{
	struct stat st;
	char *p = cstr_of(path);
	int r = stat(p, &st);
	lean_obj_res res = stat_result(r, &st);
	free(p);
	return res;
}

LEAN_EXPORT lean_obj_res lv_lstat(b_lean_obj_arg path)
{
	struct stat st;
	char *p = cstr_of(path);
	int r = lstat(p, &st);
	lean_obj_res res = stat_result(r, &st);
	free(p);
	return res;
}

LEAN_EXPORT lean_obj_res lv_fstat(uint32_t fd)
{
	struct stat st;
	int r = fstat((int)fd, &st);
	return stat_result(r, &st);
}

#define PATH1(name, call)                                         \
	LEAN_EXPORT lean_obj_res name(b_lean_obj_arg path)        \
	{                                                         \
		char *p = cstr_of(path);                          \
		int32_t rc = rc_of(call);                         \
		free(p);                                          \
		return io_i32(rc);                                \
	}

PATH1(lv_unlink, unlink(p))
PATH1(lv_chdir, chdir(p))
PATH1(lv_rmdir, rmdir(p))

LEAN_EXPORT lean_obj_res lv_chmod(b_lean_obj_arg path, uint32_t mode)
{
	char *p = cstr_of(path);
	int32_t rc = rc_of(chmod(p, (mode_t)mode));
	free(p);
	return io_i32(rc);
}

LEAN_EXPORT lean_obj_res lv_mkdir(b_lean_obj_arg path, uint32_t mode)
{
	char *p = cstr_of(path);
	int32_t rc = rc_of(mkdir(p, (mode_t)mode));
	free(p);
	return io_i32(rc);
}

LEAN_EXPORT lean_obj_res lv_access(b_lean_obj_arg path, uint32_t mode)
{
	char *p = cstr_of(path);
	int32_t rc = rc_of(access(p, (int)mode));
	free(p);
	return io_i32(rc);
}

LEAN_EXPORT lean_obj_res lv_link(b_lean_obj_arg from, b_lean_obj_arg to)
{
	char *a = cstr_of(from), *b = cstr_of(to);
	int32_t rc = rc_of(link(a, b));
	free(a);
	free(b);
	return io_i32(rc);
}

LEAN_EXPORT lean_obj_res lv_rename(b_lean_obj_arg from, b_lean_obj_arg to)
{
	char *a = cstr_of(from), *b = cstr_of(to);
	int32_t rc = rc_of(rename(a, b));
	free(a);
	free(b);
	return io_i32(rc);
}

LEAN_EXPORT lean_obj_res lv_getcwd(void)
{
	char buf[PATH_MAX + 1];
	if (getcwd(buf, sizeof buf) == NULL)
		return io_ok(mk_pair_i32(-(int32_t)errno, mk_bytes("", 0)));
	return io_ok(mk_pair_i32(0, mk_bytes(buf, strlen(buf))));
}

LEAN_EXPORT lean_obj_res lv_fsync(uint32_t fd) { return io_i32(rc_of(fsync((int)fd))); }
LEAN_EXPORT lean_obj_res lv_dup(uint32_t fd) { return io_i32(rc_of(dup((int)fd))); }
LEAN_EXPORT lean_obj_res lv_dup2(uint32_t a, uint32_t b) { return io_i32(rc_of(dup2((int)a, (int)b))); }
LEAN_EXPORT lean_obj_res lv_umask(uint32_t m) { return io_i32((int32_t)umask((mode_t)m)); }
LEAN_EXPORT lean_obj_res lv_isatty(uint32_t fd) { return io_ok(lean_box(isatty((int)fd) ? 1 : 0)); }
/* isatty with its errno: 1, or -errno (glibc isatty = tcgetattr, which stores
   ENOTTY/EBADF on failure and leaves errno alone on success) */
LEAN_EXPORT lean_obj_res lv_isatty_rc(uint32_t fd)
{
	errno = 0;
	int r = isatty((int)fd);
	return io_i32(r ? 1 : (errno ? -(int32_t)errno : 0));
}

/* (rc, readfd<<32 | writefd) */
LEAN_EXPORT lean_obj_res lv_pipe(void)
{
	int pv[2] = {0, 0};
	int r = pipe(pv);
	uint64_t packed = ((uint64_t)(uint32_t)pv[0] << 32) | (uint32_t)pv[1];
	return io_ok(mk_pair_i32(rc_of(r), lean_uint64_to_nat(packed)));
}

LEAN_EXPORT lean_obj_res lv_ttyname(uint32_t fd)
{
	char buf[PATH_MAX + 1];
	int r = ttyname_r((int)fd, buf, sizeof buf);
	if (r != 0)
		return io_ok(mk_pair_i32(-(int32_t)r, mk_bytes("", 0)));
	return io_ok(mk_pair_i32(0, mk_bytes(buf, strlen(buf))));
}

/* list directory entries (names only, excluding . and ..) */
#include <dirent.h>
LEAN_EXPORT lean_obj_res lv_readdir(b_lean_obj_arg path)
{
	char *p = cstr_of(path);
	DIR *d = opendir(p);
	free(p);
	lean_object *arr = lean_mk_empty_array();
	if (!d)
		return io_ok(mk_pair_i32(-(int32_t)errno, arr));
	struct dirent *e;
	while ((e = readdir(d)) != NULL) {
		if (strcmp(e->d_name, ".") == 0 || strcmp(e->d_name, "..") == 0)
			continue;
		arr = lean_array_push(arr, mk_bytes(e->d_name, strlen(e->d_name)));
	}
	closedir(d);
	return io_ok(mk_pair_i32(0, arr));
}

/* ------------------------------------------------------------------ */
/* environment, identity, time                                         */
/* ------------------------------------------------------------------ */

/* (1, value) if set, (0, empty) otherwise */
LEAN_EXPORT lean_obj_res lv_getenv(b_lean_obj_arg name)
{
	char *n = cstr_of(name);
	const char *v = getenv(n);
	free(n);
	if (!v)
		return io_ok(mk_pair_i32(0, mk_bytes("", 0)));
	return io_ok(mk_pair_i32(1, mk_bytes(v, strlen(v))));
}

LEAN_EXPORT lean_obj_res lv_setenv(b_lean_obj_arg name, b_lean_obj_arg value)
{
	char *n = cstr_of(name), *v = cstr_of(value);
	int32_t rc = rc_of(setenv(n, v, 1));
	free(n);
	free(v);
	return io_i32(rc);
}

/* raw argv (including argv[0]) from /proc/self/cmdline */
LEAN_EXPORT lean_obj_res lv_argv(void)
{
	lean_object *arr = lean_mk_empty_array();
	int fd = open("/proc/self/cmdline", O_RDONLY);
	if (fd < 0)
		return io_ok(arr);
	size_t cap = 65536, len = 0;
	char *buf = malloc(cap);
	for (;;) {
		if (len == cap) {
			cap *= 2;
			buf = realloc(buf, cap);
		}
		ssize_t r = read(fd, buf + len, cap - len);
		if (r <= 0)
			break;
		len += (size_t)r;
	}
	close(fd);
	size_t start = 0;
	for (size_t i = 0; i < len; i++) {
		if (buf[i] == 0) {
			arr = lean_array_push(arr, mk_bytes(buf + start, i - start));
			start = i + 1;
		}
	}
	free(buf);
	return io_ok(arr);
}

LEAN_EXPORT lean_obj_res lv_getpid(void) { return io_i32((int32_t)getpid()); }
LEAN_EXPORT lean_obj_res lv_getppid(void) { return io_i32((int32_t)getppid()); }
LEAN_EXPORT lean_obj_res lv_getuid(void) { return io_i32((int32_t)getuid()); }
LEAN_EXPORT lean_obj_res lv_geteuid(void) { return io_i32((int32_t)geteuid()); }
LEAN_EXPORT lean_obj_res lv_getgid(void) { return io_i32((int32_t)getgid()); }

/* (1, login name) or (0, empty) */
LEAN_EXPORT lean_obj_res lv_getpwuid_name(uint32_t uid)
{
	struct passwd *pw = getpwuid((uid_t)uid);
	if (!pw)
		return io_ok(mk_pair_i32(0, mk_bytes("", 0)));
	return io_ok(mk_pair_i32(1, mk_bytes(pw->pw_name, strlen(pw->pw_name))));
}

LEAN_EXPORT lean_obj_res lv_time(void)
{
	return io_ok(lean_uint64_to_nat((uint64_t)time(NULL)));
}

/* ctime(3) text for a time_t, including the trailing newline */
LEAN_EXPORT lean_obj_res lv_ctime(uint64_t t)
{
	char buf[64];
	time_t tt = (time_t)t;
	if (ctime_r(&tt, buf) == NULL)
		buf[0] = 0;
	return io_ok(mk_bytes(buf, strlen(buf)));
}

LEAN_EXPORT lean_obj_res lv_sleep_ms(uint32_t ms)
{
	struct timespec ts = {ms / 1000, (long)(ms % 1000) * 1000000L};
	int r = nanosleep(&ts, NULL);
	return io_i32(rc_of(r));
}

/* ------------------------------------------------------------------ */
/* processes                                                           */
/* ------------------------------------------------------------------ */

LEAN_EXPORT lean_obj_res lv_fork(void) { return io_i32(rc_of(fork())); }

/* execv(path, argv); returns only on failure with -errno */
LEAN_EXPORT lean_obj_res lv_execv(b_lean_obj_arg path, b_lean_obj_arg argv)
{
	size_t n = lean_array_size(argv);
	char **av = calloc(n + 1, sizeof(char *));
	for (size_t i = 0; i < n; i++)
		av[i] = cstr_of(lean_array_get_core(argv, i));
	av[n] = NULL;
	char *p = cstr_of(path);
	execv(p, av);
	int e = errno;
	for (size_t i = 0; i < n; i++)
		free(av[i]);
	free(av);
	free(p);
	return io_i32(-(int32_t)e);
}

/* wait(2): (rc = pid or -errno, raw status) */
LEAN_EXPORT lean_obj_res lv_wait(void)
{
	int st = 0;
	pid_t r = wait(&st);
	return io_ok(mk_pair_i32(rc_of(r), lean_box_uint32((uint32_t)st)));
}

LEAN_EXPORT lean_obj_res lv_waitpid(uint32_t pid, uint32_t options)
{
	int st = 0;
	pid_t r = waitpid((pid_t)(int32_t)pid, &st, (int)options);
	return io_ok(mk_pair_i32(rc_of(r), lean_box_uint32((uint32_t)st)));
}

LEAN_EXPORT lean_obj_res lv_kill(uint32_t pid, uint32_t sig)
{
	return io_i32(rc_of(kill((pid_t)(int32_t)pid, (int)sig)));
}

/* terminate immediately (used in forked children and for final exit) */
LEAN_EXPORT lean_obj_res lv_exit(uint32_t code)
{
	_exit((int)code);
	return io_i32(0);
}

/*
 * D-008 class 1 (deterministic fault of the reference): die from signal
 * `sig` exactly as the reference does at that point.  The disposition is
 * reset to the default first (the Lean runtime installs its own SIGSEGV
 * handler for stack-overflow detection), the signal is unblocked in this
 * thread and then sent to the whole process.  Pending output in the
 * editor's own buffers is lost, as in the reference.
 */
LEAN_EXPORT lean_obj_res lv_crash(uint32_t sig)
{
	struct sigaction sa;
	sigset_t set;
	memset(&sa, 0, sizeof sa);
	sa.sa_handler = SIG_DFL;
	sigemptyset(&sa.sa_mask);
	sigaction((int)sig, &sa, NULL);
	sigemptyset(&set);
	sigaddset(&set, (int)sig);
	pthread_sigmask(SIG_UNBLOCK, &set, NULL);
	kill(getpid(), (int)sig);
	for (;;)
		pause();
	return io_i32(0);
}

LEAN_EXPORT lean_obj_res lv_getpgrp(void) { return io_i32((int32_t)getpgrp()); }
LEAN_EXPORT lean_obj_res lv_tcgetpgrp(uint32_t fd) { return io_i32(rc_of(tcgetpgrp((int)fd))); }
LEAN_EXPORT lean_obj_res lv_tcsetpgrp(uint32_t fd, uint32_t pg)
{
	return io_i32(rc_of(tcsetpgrp((int)fd, (pid_t)pg)));
}
LEAN_EXPORT lean_obj_res lv_setpgid(uint32_t pid, uint32_t pg)
{
	return io_i32(rc_of(setpgid((pid_t)pid, (pid_t)pg)));
}

/* ------------------------------------------------------------------ */
/* signals                                                             */
/* ------------------------------------------------------------------ */

#define LV_NSIG 65
static volatile sig_atomic_t sig_pending[LV_NSIG];
static volatile sig_atomic_t sig_any;
static pthread_t main_thread;
static int main_thread_set;

static void lv_handler(int sig)
{
	int e = errno;
	if (main_thread_set && !pthread_equal(pthread_self(), main_thread)) {
		pthread_kill(main_thread, sig);
		errno = e;
		return;
	}
	if (sig > 0 && sig < LV_NSIG) {
		sig_pending[sig] = 1;
		sig_any = 1;
	}
	errno = e;
}

/*
 * lv_signal(sig, mode): mode 0 = SIG_DFL, 1 = SIG_IGN, 2 = catch (set flag).
 * Returns the previous mode (0, 1, 2) or -errno.  Handlers are installed
 * without SA_RESTART so blocking reads return EINTR.
 */
LEAN_EXPORT lean_obj_res lv_signal(uint32_t sig, uint32_t mode)
{
	struct sigaction sa, old;
	if (!main_thread_set) {
		main_thread = pthread_self();
		main_thread_set = 1;
	}
	memset(&sa, 0, sizeof sa);
	sigemptyset(&sa.sa_mask);
	sa.sa_flags = 0;
	sa.sa_handler = mode == 0 ? SIG_DFL : mode == 1 ? SIG_IGN : lv_handler;
	if (sigaction((int)sig, &sa, &old) < 0)
		return io_i32(-(int32_t)errno);
	return io_i32(old.sa_handler == SIG_DFL ? 0 : old.sa_handler == SIG_IGN ? 1 : 2);
}

/* current disposition without changing it */
LEAN_EXPORT lean_obj_res lv_signal_query(uint32_t sig)
{
	struct sigaction old;
	if (sigaction((int)sig, NULL, &old) < 0)
		return io_i32(-(int32_t)errno);
	return io_i32(old.sa_handler == SIG_DFL ? 0 : old.sa_handler == SIG_IGN ? 1 : 2);
}

/* test-and-clear the pending flag of one signal */
LEAN_EXPORT lean_obj_res lv_sig_take(uint32_t sig)
{
	int r = 0;
	if (sig < LV_NSIG && sig_pending[sig]) {
		sig_pending[sig] = 0;
		r = 1;
	}
	return io_ok(lean_box(r));
}

/* cheap check: has any caught signal arrived since the last lv_sig_clear_any */
LEAN_EXPORT lean_obj_res lv_sig_any(void)
{
	int r = sig_any ? 1 : 0;
	sig_any = 0;
	return io_ok(lean_box(r));
}

/* pure peek (does not clear): has a caught signal arrived since the last
 * lv_sig_any?  The argument only keeps the call from being shared. */
LEAN_EXPORT uint8_t lv_sig_peek(b_lean_obj_arg n)
{
	(void)n;
	return sig_any ? 1 : 0;
}

LEAN_EXPORT lean_obj_res lv_alarm(uint32_t secs) { return io_i32((int32_t)alarm(secs)); }

/* block (how=0) / unblock (how=1) one signal in the calling thread */
LEAN_EXPORT lean_obj_res lv_sigmask(uint32_t how, uint32_t sig)
{
	sigset_t s;
	sigemptyset(&s);
	sigaddset(&s, (int)sig);
	int r = pthread_sigmask(how == 0 ? SIG_BLOCK : SIG_UNBLOCK, &s, NULL);
	return io_i32(r == 0 ? 0 : -(int32_t)r);
}

/* ------------------------------------------------------------------ */
/* terminal                                                            */
/* ------------------------------------------------------------------ */

/* (rc, raw struct termios bytes) */
LEAN_EXPORT lean_obj_res lv_tcgetattr(uint32_t fd)
{
	struct termios t;
	memset(&t, 0, sizeof t);
	int r = tcgetattr((int)fd, &t);
	return io_ok(mk_pair_i32(rc_of(r), mk_bytes(&t, sizeof t)));
}

LEAN_EXPORT lean_obj_res lv_tcsetattr(uint32_t fd, uint32_t when, b_lean_obj_arg raw)
{
	struct termios t;
	if (lean_sarray_size(raw) != sizeof t)
		return io_i32(-EINVAL);
	memcpy(&t, lean_sarray_cptr(raw), sizeof t);
	return io_i32(rc_of(tcsetattr((int)fd, (int)when, &t)));
}

LEAN_EXPORT lean_obj_res lv_cfgetospeed(b_lean_obj_arg raw)
{
	struct termios t;
	if (lean_sarray_size(raw) != sizeof t)
		return io_i32(-EINVAL);
	memcpy(&t, lean_sarray_cptr(raw), sizeof t);
	return io_i32((int32_t)cfgetospeed(&t));
}

/* (rc, rows<<16 | cols) */
LEAN_EXPORT lean_obj_res lv_winsize(uint32_t fd)
{
	struct winsize w;
	memset(&w, 0, sizeof w);
	int r = ioctl((int)fd, TIOCGWINSZ, &w);
	return io_ok(mk_pair_i32(rc_of(r), lean_box_uint32(((uint32_t)w.ws_row << 16) | w.ws_col)));
}

/* _POSIX_VDISABLE value for the terminal (fpathconf(_PC_VDISABLE)) */
LEAN_EXPORT lean_obj_res lv_vdisable(uint32_t fd)
{
	long v = fpathconf((int)fd, _PC_VDISABLE);
	return io_i32((int32_t)v);
}

/* poll fd for input: 1 readable, 0 timeout, -errno (timeout_ms < 0: forever) */
LEAN_EXPORT lean_obj_res lv_poll_read(uint32_t fd, uint32_t timeout_ms)
{
	struct pollfd p = {(int)fd, POLLIN, 0};
	int r = poll(&p, 1, (int)(int32_t)timeout_ms);
	return io_i32(r < 0 ? -(int32_t)errno : (r > 0 ? 1 : 0));
}

/* ------------------------------------------------------------------ */
/* terminal capabilities (libtinfo termcap emulation)                  */
/* ------------------------------------------------------------------ */

static char tc_entry[8192];
#define TC_ERRNO_UNTOUCHED 0x7fff0001
static int tc_errno = TC_ERRNO_UNTOUCHED;

LEAN_EXPORT lean_obj_res lv_tgetent(b_lean_obj_arg name)
{
	char *n = cstr_of(name);
	/* The library's errno stores are part of the reference's state (ncurses:
	   ENOENT from the terminfo directory search, 0 from _nc_get_screensize's
	   `errno = 0`, ENOTTY when fd 1 is not a terminal): run it with a sentinel
	   in errno and hand back what it left there (fix29). */
	errno = TC_ERRNO_UNTOUCHED;
	int r = tgetent(tc_entry, n);
	tc_errno = errno;
	free(n);
	return io_i32((int32_t)r);
}

/* errno left by the last lv_tgetent's library call, -1 if it stored nothing */
LEAN_EXPORT lean_obj_res lv_tgetent_errno(void)
{
	return io_i32(tc_errno == TC_ERRNO_UNTOUCHED ? -1 : (int32_t)tc_errno);
}

LEAN_EXPORT lean_obj_res lv_tgetflag(b_lean_obj_arg id)
{
	char *n = cstr_of(id);
	int r = tgetflag(n);
	free(n);
	return io_i32((int32_t)r);
}

LEAN_EXPORT lean_obj_res lv_tgetnum(b_lean_obj_arg id)
{
	char *n = cstr_of(id);
	int r = tgetnum(n);
	free(n);
	return io_i32((int32_t)r);
}

/* (1, string) if present, (0, empty) if absent */
LEAN_EXPORT lean_obj_res lv_tgetstr(b_lean_obj_arg id)
{
	char area[4096];
	char *ap = area;
	char *n = cstr_of(id);
	char *s = tgetstr(n, &ap);
	free(n);
	if (s == NULL || s == (char *)-1)
		return io_ok(mk_pair_i32(0, mk_bytes("", 0)));
	return io_ok(mk_pair_i32(1, mk_bytes(s, strlen(s))));
}

LEAN_EXPORT lean_obj_res lv_tgoto(b_lean_obj_arg cap, uint32_t col, uint32_t line)
{
	char *c = cstr_of(cap);
	char *s = tgoto(c, (int)col, (int)line);
	lean_obj_res r = mk_bytes(s ? s : "", s ? strlen(s) : 0);
	free(c);
	return io_ok(r);
}

static char *tp_buf;
static size_t tp_len, tp_cap;
static int tp_putc(int c)
{
	if (tp_len == tp_cap) {
		tp_cap = tp_cap ? tp_cap * 2 : 256;
		tp_buf = realloc(tp_buf, tp_cap);
	}
	tp_buf[tp_len++] = (char)c;
	return c;
}

/* tputs(str, affcnt) with the library globals ospeed/PC set as given;
   returns the bytes the library would have emitted */
LEAN_EXPORT lean_obj_res lv_tputs(b_lean_obj_arg str, uint32_t affcnt, uint32_t osp, uint32_t pc)
{
	char *s = cstr_of(str);
	ospeed = (short)osp;
	PC = (char)pc;
	tp_len = 0;
	tputs(s, (int)affcnt, tp_putc);
	free(s);
	return io_ok(mk_bytes(tp_buf, tp_len));
}

/* ------------------------------------------------------------------ */
/* locale primitives                                                   */
/* ------------------------------------------------------------------ */

/* setlocale(LC_CTYPE, ""); returns MB_CUR_MAX */
LEAN_EXPORT lean_obj_res lv_setlocale_ctype(void)
{
	setlocale(LC_CTYPE, "");
	return io_i32((int32_t)MB_CUR_MAX);
}

/* setlocale(LC_ALL-less categories used by the helpers): LC_COLLATE */
LEAN_EXPORT lean_obj_res lv_setlocale_collate(void)
{
	setlocale(LC_COLLATE, "");
	return io_i32(0);
}

static int mb_eilseq_seen;

/*
 * mbtowc on data[off .. off+maxlen): returns n<<32 | wc where n is the
 * mbtowc return value as a signed 32-bit quantity (-1 invalid, 0 NUL).
 */
LEAN_EXPORT uint64_t lv_mbtowc(b_lean_obj_arg data, size_t off, size_t maxlen)
{
	size_t sz = lean_sarray_size(data);
	wchar_t wc = 0;
	char tmp[MB_LEN_MAX + 1];
	size_t n = 0;
	if (off < sz) {
		n = sz - off;
		if (n > maxlen)
			n = maxlen;
		if (n > MB_LEN_MAX)
			n = MB_LEN_MAX;
		memcpy(tmp, lean_sarray_cptr(data) + off, n);
	}
	/* C strings are NUL terminated: bytes past the end read as NUL */
	if (n < MB_LEN_MAX)
		tmp[n++] = 0;
	mbtowc(NULL, NULL, 0);
	int saved = errno;
	errno = 0;
	int r = mbtowc(&wc, tmp, n);
	if (errno == EILSEQ)	/* the store the reference's libuxre_mb2wc makes (fix29) */
		mb_eilseq_seen = 1;
	errno = saved;
	return ((uint64_t)(uint32_t)(int32_t)r << 32) | (uint32_t)wc;
}

/* The regex engine's mbtowc calls (lv_mbtowc above, Regex.Env.mbtowc) run
   inside pure code; their errno store (EILSEQ, libuxre stubs.c:48) is carried
   out of a regcomp/regexec through this flag: cleared before the call, read
   after it (the argument only orders the read after the engine's result). */
LEAN_EXPORT lean_obj_res lv_mb_eilseq_reset(void)
{
	mb_eilseq_seen = 0;
	return io_i32(0);
}

LEAN_EXPORT lean_obj_res lv_mb_eilseq_take(b_lean_obj_arg dep)
{
	(void)dep;
	int v = mb_eilseq_seen;
	mb_eilseq_seen = 0;
	return io_i32(v);
}

/* mbtowc as the editor calls it, with its errno: bits 0-31 wc, bits 32-47 the
   result (int16), bits 48-63 the errno mbtowc left (0xffff: none).  glibc's
   mbtowc stores EILSEQ for an invalid sequence and nothing on success or for an
   incomplete one (mbrtowc's -2 folded into -1) (fix29). */
LEAN_EXPORT uint64_t lv_mbtowc_e(b_lean_obj_arg data, size_t off, size_t maxlen)
{
	size_t sz = lean_sarray_size(data);
	wchar_t wc = 0;
	char tmp[MB_LEN_MAX + 1];
	size_t n = 0;
	if (off < sz) {
		n = sz - off;
		if (n > maxlen)
			n = maxlen;
		if (n > MB_LEN_MAX)
			n = MB_LEN_MAX;
		memcpy(tmp, lean_sarray_cptr(data) + off, n);
	}
	if (n < MB_LEN_MAX)
		tmp[n++] = 0;
	mbtowc(NULL, NULL, 0);
	int saved = errno;
	errno = 0x7fff0001;
	int r = mbtowc(&wc, tmp, n);
	int e = errno;
	errno = saved;
	uint64_t ev = e == 0x7fff0001 ? 0xffff : (uint64_t)(uint16_t)e;
	return (ev << 48) | ((uint64_t)(uint16_t)(int16_t)r << 32) | (uint32_t)wc;
}

LEAN_EXPORT lean_obj_res lv_wctomb(uint32_t wc)
{
	char buf[MB_LEN_MAX + 1];
	if (wctomb(NULL, 0)) { }
	int n = wctomb(buf, (wchar_t)wc);
	if (n < 0)
		n = 0;
	return mk_bytes(buf, (size_t)n);
}

LEAN_EXPORT uint32_t lv_wcwidth(uint32_t wc) { return (uint32_t)(int32_t)wcwidth((wchar_t)wc); }

/* class: 0 print 1 alpha 2 alnum 3 digit 4 space 5 upper 6 lower 7 punct
          8 cntrl 9 graph 10 xdigit 11 blank */
LEAN_EXPORT uint8_t lv_iswclass(uint8_t cls, uint32_t wc)
{
	wint_t c = (wint_t)wc;
	switch (cls) {
	case 0: return iswprint(c) != 0;
	case 1: return iswalpha(c) != 0;
	case 2: return iswalnum(c) != 0;
	case 3: return iswdigit(c) != 0;
	case 4: return iswspace(c) != 0;
	case 5: return iswupper(c) != 0;
	case 6: return iswlower(c) != 0;
	case 7: return iswpunct(c) != 0;
	case 8: return iswcntrl(c) != 0;
	case 9: return iswgraph(c) != 0;
	case 10: return iswxdigit(c) != 0;
	case 11: return iswblank(c) != 0;
	}
	return 0;
}

/*
 * <ctype.h> classification with an argument above 255 (a wide character
 * handed to a byte ctype function by the reference: ex_re.c:1035,
 * ex_cmds2.c:104, MB-014).  C undefined behaviour; glibc indexes its
 * class table past its end, i.e. reads the locale data that follows it.
 * That read is deterministic for the pinned libc and locale files, and the
 * candidate performs the very same call (D-008 class 2).
 */
LEAN_EXPORT uint8_t lv_isclass_wide(uint8_t cls, uint32_t ch)
{
	int c = (int)ch;
	switch (cls) {
	case 1: return isalpha(c) != 0;
	case 3: return isdigit(c) != 0;
	}
	return 0;
}

/* single-byte <ctype.h> classification in the current locale (c in 0..255) */
LEAN_EXPORT uint8_t lv_isclass(uint8_t cls, uint32_t ch)
{
	int c = (int)(ch & 0377);
	switch (cls) {
	case 0: return isprint(c) != 0;
	case 1: return isalpha(c) != 0;
	case 2: return isalnum(c) != 0;
	case 3: return isdigit(c) != 0;
	case 4: return isspace(c) != 0;
	case 5: return isupper(c) != 0;
	case 6: return islower(c) != 0;
	case 7: return ispunct(c) != 0;
	case 8: return iscntrl(c) != 0;
	case 9: return isgraph(c) != 0;
	case 10: return isxdigit(c) != 0;
	case 11: return isblank(c) != 0;
	}
	return 0;
}

LEAN_EXPORT uint32_t lv_towupper(uint32_t wc) { return (uint32_t)towupper((wint_t)wc); }
LEAN_EXPORT uint32_t lv_towlower(uint32_t wc) { return (uint32_t)towlower((wint_t)wc); }
LEAN_EXPORT uint32_t lv_toupper(uint32_t c) { return (uint32_t)toupper((int)(c & 0377)); }
LEAN_EXPORT uint32_t lv_tolower(uint32_t c) { return (uint32_t)tolower((int)(c & 0377)); }

/* iswctype(wc, wctype(name)): 1/0, or 2 if the class name is unknown */
LEAN_EXPORT uint8_t lv_iswctype_name(b_lean_obj_arg name, uint32_t wc)
{
	char *n = cstr_of(name);
	wctype_t t = wctype(n);
	free(n);
	if (t == (wctype_t)0)
		return 2;
	return iswctype((wint_t)wc, t) != 0;
}

/* btowc / wctob for single-byte locales */
LEAN_EXPORT uint32_t lv_btowc(uint32_t c) { return (uint32_t)btowc((int)(c & 0377)); }

/* ------------------------------------------------------------------ */
/* primitives used by the exrecover / expreserve helper ports          */
/* ------------------------------------------------------------------ */
#include <sys/mman.h>
#include <sys/utsname.h>

/* strerror(3) text of an errno value */
LEAN_EXPORT lean_obj_res lv_strerror(uint32_t errnum)
{
	const char *s = strerror((int)errnum);
	return io_ok(mk_bytes(s, strlen(s)));
}

/*
 * ctime(3) exactly as the reference helpers call it (the static-buffer
 * variant: unlike ctime_r it does not fail for years beyond 9999).
 * (1, text including the trailing newline) or (0, empty) when ctime()
 * returns NULL.
 */
#define CT_ERRNO_UNTOUCHED 0x7fff0002
static int ct_errno = CT_ERRNO_UNTOUCHED;

LEAN_EXPORT lean_obj_res lv_ctime_static(uint64_t t)
{
	time_t tt = (time_t)t;
	/* ctime's errno stores are part of the helpers' state (glibc's tzset
	   leaves ENOENT for a TZ naming a missing zone file, read later by a
	   perror after a short read, exrecover.c:255/287): run it with a
	   sentinel in errno and keep what it left there (fix29c). */
	errno = CT_ERRNO_UNTOUCHED;
	const char *s = ctime(&tt);
	ct_errno = errno;
	if (!s)
		return io_ok(mk_pair_i32(0, mk_bytes("", 0)));
	return io_ok(mk_pair_i32(1, mk_bytes(s, strlen(s))));
}

/* errno left by the last lv_ctime_static's ctime, -1 if it stored nothing */
LEAN_EXPORT lean_obj_res lv_ctime_errno(void)
{
	return io_i32(ct_errno == CT_ERRNO_UNTOUCHED ? -1 : (int32_t)ct_errno);
}

LEAN_EXPORT lean_obj_res lv_chown(b_lean_obj_arg path, uint32_t uid, uint32_t gid)
{
	char *p = cstr_of(path);
	int32_t rc = rc_of(chown(p, (uid_t)uid, (gid_t)gid));
	free(p);
	return io_i32(rc);
}

LEAN_EXPORT lean_obj_res lv_setuid(uint32_t uid) { return io_i32(rc_of(setuid((uid_t)uid))); }

/* uname(2) nodename */
LEAN_EXPORT lean_obj_res lv_uname_nodename(void)
{
	struct utsname ut;
	memset(&ut, 0, sizeof ut);
	uname(&ut);
	return io_ok(mk_bytes(ut.nodename, strlen(ut.nodename)));
}

/*
 * Signal dispositions inherited from the parent process, recorded before the
 * Lean runtime starts (it sets SIGPIPE to SIG_IGN and installs SIGSEGV/SIGBUS
 * handlers).  A program that must behave like a plain C program restores them.
 */
static unsigned char lv_initial_sig[LV_NSIG];

__attribute__((constructor)) static void lv_record_initial_signals(void)
{
	for (int s = 1; s < LV_NSIG; s++) {
		struct sigaction old;
		if (sigaction(s, NULL, &old) == 0)
			lv_initial_sig[s] = old.sa_handler == SIG_IGN ? 1 : 0;
	}
}

/* 0 = SIG_DFL, 1 = SIG_IGN at process start */
LEAN_EXPORT lean_obj_res lv_initial_sigmode(uint32_t sig)
{
	return io_i32(sig < LV_NSIG ? (int32_t)lv_initial_sig[sig] : 0);
}

/*
 * Would the kernel grant n more bytes of private writable memory right now?
 * (anonymous mmap + munmap; nothing stays mapped).  0 or -errno.  Stands in
 * for the reference helper's sbrk() of its line table.
 */
LEAN_EXPORT lean_obj_res lv_vm_probe(uint64_t n)
{
	if (n == 0)
		return io_i32(0);
	void *p = mmap(NULL, (size_t)n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
	if (p == MAP_FAILED)
		return io_i32(-(int32_t)errno);
	munmap(p, (size_t)n);
	return io_i32(0);
}

/* ------------------------------------------------------------------ */
/* session / process-group queries and incremental multibyte decoding  */
/* ------------------------------------------------------------------ */

LEAN_EXPORT lean_obj_res lv_getsid(uint32_t pid) { return io_i32(rc_of(getsid((pid_t)pid))); }
LEAN_EXPORT lean_obj_res lv_getpgid(uint32_t pid) { return io_i32(rc_of(getpgid((pid_t)pid))); }

/*
 * mbrtowc on the complete byte sequence `data` with a fresh conversion
 * state: returns n<<32 | wc where n (signed 32-bit) is the mbrtowc result:
 * -2 incomplete, -1 invalid, 0 NUL, otherwise the number of bytes consumed.
 */
LEAN_EXPORT uint64_t lv_mbrtowc(b_lean_obj_arg data)
{
	mbstate_t st;
	wchar_t wc = 0;
	memset(&st, 0, sizeof st);
	size_t r = mbrtowc(&wc, (const char *)lean_sarray_cptr(data), lean_sarray_size(data), &st);
	int32_t n = r == (size_t)-2 ? -2 : r == (size_t)-1 ? -1 : (int32_t)r;
	return ((uint64_t)(uint32_t)n << 32) | (uint32_t)wc;
}

/*
 * The Lean runtime's libuv event loop is never created.
 *
 * lean_initialize_runtime_module() calls initialize_libuv() (runtime member
 * libuv.cpp.o), which registers the external classes of Std.Internal.UV
 * (timers, TCP/UDP sockets, signal handles) and starts lean::global_ev: the
 * default uv loop plus a thread running uv_run on it.  The loop holds eight
 * descriptors (epoll, two io_uring, two pipes, eventfd; close-on-exec).  A C
 * program has none of them: under RLIMIT_NOFILE n the reference can use
 * descriptor numbers 3 .. n-1, and with the loop the candidate ran out eight
 * descriptors earlier (V29.LIM017.CHAIN12_NOFILE16: 4 nested :source levels
 * instead of 12; under a limit of 11 or less the program could not start).
 *
 * The editor and its helpers never use the loop: they import nothing from
 * Std.Internal (no IO.sleep / async / timers / sockets / uv signals); child
 * processes, pipes, terminals and signals all go through this file.  So the
 * three external symbols of libuv.cpp.o are defined here: the linker then
 * resolves the runtime's reference to initialize_libuv() to this no-op and
 * never pulls in that member, nor (through it) the timer/TCP/UDP/signal/
 * event-loop members.  If anything did still need the member the link would
 * fail with duplicate definitions; it cannot be pulled in silently.
 * lean_setup_args (main(): argv = lean_setup_args(argc, argv)) only handed
 * argv to uv_setup_args, which copies it for uv_set_process_title (unused).
 */
LEAN_EXPORT void initialize_libuv(void) {}

LEAN_EXPORT char **lean_setup_args(int argc, char **argv)
{
	(void)argc;
	return argv;
}

extern unsigned int uv_version(void);
LEAN_EXPORT lean_obj_res lean_libuv_version(lean_obj_arg unit)
{
	(void)unit;
	return lean_box(uv_version());
}

/*
 * Standard descriptors (0-2) that are closed when the program starts.  The
 * Lean runtime opens descriptors of its own during start-up (event loop); if
 * 0-2 are free it would occupy them, and a program that then treats 0-2 as
 * "its" standard descriptors (close(1); open(...) as the helpers do) would
 * operate on the runtime's descriptors.  So each closed standard descriptor
 * is parked on /dev/null before the runtime starts; lv_restore_closed_stdio()
 * closes the parked ones again, giving the program the descriptor table a C
 * program would have seen.
 */
static unsigned char lv_stdio_parked[3];

/*
 * Descriptor numbers.  The reference is a plain C program: the first
 * descriptor it opens is 3 (the temp file), a pipe made next is 4/5, and so
 * on.  Those numbers are visible to child processes that inherit them (the
 * glob child keeps the temp file and the pipe's write end open, a sourced
 * file's saved stdin stays open across `!`), e.g. through /proc/self/fd.
 * The Lean runtime used to open descriptors of its own during start-up (the
 * libuv event loop: eight of them, all close-on-exec); without precautions
 * they took 3-10 and pushed the editor's descriptors up.  The loop is no
 * longer created (initialize_libuv above), and the runtime then opens only
 * /dev/urandom, transiently, while the modules are initialised; the
 * reservation below is kept as a guard for anything the runtime might still
 * open before `main`.  So every free descriptor below
 * LV_FD_RESERVE_TOP is reserved before the runtime starts and released by
 * lv_editor_thread_init(), the first thing `main` does: the runtime's
 * descriptors end up at LV_FD_RESERVE_TOP and above, and the program sees
 * the descriptor table a C program would have seen.
 */
#define LV_FD_RESERVE_TOP 64
#define LV_FD_RUNTIME_ROOM 16	/* descriptors the runtime may need at start-up */
static unsigned char lv_fd_reserved[LV_FD_RESERVE_TOP];

__attribute__((constructor)) static void lv_park_closed_stdio(void)
{
	for (int fd = 0; fd < 3; fd++) {
		if (fcntl(fd, F_GETFD) < 0 && errno == EBADF) {
			int n = open("/dev/null", O_RDWR);
			if (n == fd) {
				lv_stdio_parked[fd] = 1;
			} else if (n >= 0) {
				if (dup2(n, fd) == fd)
					lv_stdio_parked[fd] = 1;
				close(n);
			}
		}
	}
	/* after 0-2 are settled: reserve the free low descriptors, leaving
	 * LV_FD_RUNTIME_ROOM descriptors below a low RLIMIT_NOFILE for the
	 * runtime (otherwise it cannot start under such a limit) */
	int top = LV_FD_RESERVE_TOP;
	struct rlimit rl;
	if (getrlimit(RLIMIT_NOFILE, &rl) == 0 && rl.rlim_cur != RLIM_INFINITY &&
	    rl.rlim_cur < (rlim_t)(LV_FD_RESERVE_TOP + LV_FD_RUNTIME_ROOM))
		top = (int)rl.rlim_cur - LV_FD_RUNTIME_ROOM;
	for (;;) {
		if (top <= 3)
			break;
		int n = open("/dev/null", O_RDONLY | O_CLOEXEC);
		if (n < 0)
			break;
		if (n >= top) {
			close(n);
			break;
		}
		lv_fd_reserved[n] = 1;
	}
}

/* release the descriptors reserved by the constructor above */
static void lv_release_reserved_fds(void)
{
	for (int fd = 0; fd < LV_FD_RESERVE_TOP; fd++) {
		if (lv_fd_reserved[fd]) {
			close(fd);
			lv_fd_reserved[fd] = 0;
		}
	}
}

/* close the standard descriptors parked by lv_park_closed_stdio; returns
 * a bit mask of the descriptors that were closed (bit n = fd n) */
LEAN_EXPORT lean_obj_res lv_restore_closed_stdio(void)
{
	int32_t mask = 0;
	for (int fd = 0; fd < 3; fd++) {
		if (lv_stdio_parked[fd]) {
			close(fd);
			lv_stdio_parked[fd] = 0;
			mask |= 1 << fd;
		}
	}
	return io_i32(mask);
}

/* ------------------------------------------------------------------ */
/* editor thread set-up                                                */
/* ------------------------------------------------------------------ */

/*
 * The Lean runtime runs the program's `main` on a dedicated thread with a
 * large stack; the process's initial thread only waits for it, and the
 * runtime owns one more helper thread.  To make asynchronous signals behave
 * as in a single-threaded program (delivered to the thread that runs the
 * editor, interrupting its blocking read with EINTR), every asynchronous
 * signal is blocked in the initial thread before the runtime starts (so all
 * runtime threads inherit the blocked mask) and the editor thread restores
 * the mask the process was started with.  Children forked by the editor
 * thread therefore inherit exactly the mask the reference's children see.
 */
static sigset_t lv_orig_mask;
static int lv_mask_saved;

__attribute__((constructor)) static void lv_block_async_signals(void)
{
	sigset_t s;
	sigfillset(&s);
	sigdelset(&s, SIGSEGV);
	sigdelset(&s, SIGBUS);
	sigdelset(&s, SIGFPE);
	sigdelset(&s, SIGILL);
	sigdelset(&s, SIGABRT);
	sigdelset(&s, SIGTRAP);
	sigdelset(&s, SIGSYS);
	if (pthread_sigmask(SIG_BLOCK, &s, &lv_orig_mask) == 0)
		lv_mask_saved = 1;
}

/* Must be the first thing the program's Lean `main` does. */
LEAN_EXPORT lean_obj_res lv_editor_thread_init(void)
{
	main_thread = pthread_self();
	main_thread_set = 1;
	lv_release_reserved_fds();
	if (lv_mask_saved)
		pthread_sigmask(SIG_SETMASK, &lv_orig_mask, NULL);
	return io_i32(0);
}

/* ------------------------------------------------------------------ */
/* mutable cell store                                                  */
/* ------------------------------------------------------------------ */

/*
 * Storage for the editor's global mutable variables (`Vi.Cell`).  A Lean
 * `IO.Ref` created by `initialize` is a persistent object, and the runtime
 * marks every value stored in a persistent reference as shared between
 * threads, after which arrays and byte buffers can never be updated in place
 * again.  The engine's state is owned by one thread, so its variables are
 * kept in this plain table instead: values keep their ordinary reference
 * counts and stay uniquely owned across take/put.  No editor logic here.
 */
lean_object **lv_cells;	/* also read inline by CODE/Vi/Basic.lean (cell primitives) */
static size_t lv_ncells, lv_cells_cap;

/* These are `BaseIO` primitives: the result is the bare value (no IO result
   wrapper), as the Lean compiler expects for the non-failing monad. */
LEAN_EXPORT size_t lv_cell_new(lean_obj_arg v)
{
	if (lv_ncells == lv_cells_cap) {
		lv_cells_cap = lv_cells_cap ? lv_cells_cap * 2 : 1024;
		lv_cells = realloc(lv_cells, lv_cells_cap * sizeof *lv_cells);
		if (!lv_cells)
			abort();
	}
	if (lv_ncells == 0)
		lv_cells[lv_ncells++] = lean_box(0);	/* index 0 means "not allocated" */
	lv_cells[lv_ncells] = v;
	return lv_ncells++;
}

LEAN_EXPORT lean_obj_res lv_cell_get(size_t i)
{
	lean_object *o = lv_cells[i];
	lean_inc(o);
	return o;
}

LEAN_EXPORT lean_obj_res lv_cell_set(size_t i, lean_obj_arg v)
{
	lean_object *old = lv_cells[i];
	lv_cells[i] = v;
	lean_dec(old);
	return lean_box(0);
}

/* move the value out, leaving a scalar placeholder (caller must put back) */
LEAN_EXPORT lean_obj_res lv_cell_take(size_t i)
{
	lean_object *o = lv_cells[i];
	lv_cells[i] = lean_box(0);
	return o;
}

/* Table index of a cell, given its `slot : IO.Ref USize` and initial value
   (`Cell.index` of CODE/Vi/Basic.lean done natively).  The slot ref is created by
   `initialize`, so the runtime marks it multi-threaded: `ST.Ref.get` would
   do two atomic exchanges plus an atomic inc/dec of the boxed index on every
   cell access.  All cells are used only by the editor thread, so the boxed
   index is read with a plain load; on first use the entry is allocated and
   a fresh box is stored (the initial box(0) object is left alone). */
static inline size_t lv_cell_index(b_lean_obj_arg slot, b_lean_obj_arg init)
{
	lean_ref_object *r = lean_to_ref(slot);
	size_t i = lean_unbox_usize(r->m_value);
	if (i != 0)
		return i;
	lean_inc(init);
	i = lv_cell_new(init);
	r->m_value = lean_box_usize(i);
	return i;
}

LEAN_EXPORT size_t lv_cell_sindex(b_lean_obj_arg slot, b_lean_obj_arg init)
{
	return lv_cell_index(slot, init);
}

/* Session 11 (D-055): the native line-table loops (lv_lt_*) and strlen
   (lv_cstrlen_from) that used to follow here were removed.  The line table
   is a Lean `ByteArray` (CODE/Vi/Core/LineTab.lean) whose block moves use the
   Lean-core primitive ByteArray.copySlice; strlen is Lean code
   (CODE/Vi/CStr.lean, cstrlenFromImpl).  This file holds OS, terminal, locale and
   runtime-plumbing primitives only. */
