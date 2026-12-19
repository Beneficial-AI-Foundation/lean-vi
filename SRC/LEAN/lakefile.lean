import Lake
open Lake DSL System

/-!
lean-vi: the Lake project of the editor (`ex`, installed also as vi, view, edit, vedit) and its
helpers `exrecover` and `expreserve`.

Layout (VeriApps convention): `CODE` is the implementation, `SPEC` the specification statements,
`PROOF` the proofs.  The three libraries and the editor are the default targets, so a plain
`lake build` checks every proof.  The other executables are built by name:

    lake build exrecover expreserve      -- the helpers the release ships
    lake build retest implequiv          -- test drivers

No `srcDir`: module `A.B` is the file `A/B.lean`.  Every executable root (`CODE.Main`,
`CODE.ExrecoverMain`, `CODE.ExpreserveMain`, `CODE.RegexTest`, `Tests.ImplEquiv`) is a module of
no library.
-/

package «leanvi» where
  version := v!"1.0.7"

/-- The terminal capability library, which every program links: `libtinfo` (ncurses) on Linux,
the system's `libncurses` on macOS (through the stub file of the Command Line Tools' SDK).
On Linux, Lake takes the first existing path in Debian/Ubuntu, Arch Linux, Fedora order.
If none exists, it keeps the Debian path so the linker reports the missing library. -/
def termLibArgs : Array String :=
  if System.Platform.isOSX then
    #["/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/lib/libncurses.tbd"]
  else
    run_io
      let debian := "/lib/x86_64-linux-gnu/libtinfo.so.6"
      for path in [debian, "/usr/lib/libtinfo.so.6", "/usr/lib64/libtinfo.so.6"] do
        if ← FilePath.pathExists path then
          return #["-Wl,--allow-shlib-undefined", path]
      return #["-Wl,--allow-shlib-undefined", debian]

/-- Native OS adapter (termios, signals, processes, terminfo access, locale): `lvplat.c`, on macOS
through `lvplat_darwin.c`, which includes it. -/
target lvplat.o pkg : FilePath := do
  let oFile := pkg.buildDir / "native" / "lvplat.o"
  let common ← inputTextFile <| pkg.dir / ".." / "NATIVE" / "lvplat.c"
  let srcJob ← if System.Platform.isOSX then do
      let darwin ← inputTextFile <| pkg.dir / ".." / "NATIVE" / "lvplat_darwin.c"
      pure <| common.zipWith (fun _ d => d) darwin
    else pure common
  let inc := (← getLeanIncludeDir).toString
  -- -ffile-prefix-map: lean.h's assert() strings would otherwise embed the
  -- toolchain path and make the binary depend on where the toolchain is
  -- installed.
  -- weak (untraced) arguments: the paths; traced: the code-generation flags
  -- (-g0: no debug information, so no build path can enter the object).
  let weak := #["-I", inc,
    s!"-ffile-prefix-map={inc}=/lean-toolchain/include",
    s!"-ffile-prefix-map={pkg.dir}=."]
  buildO oFile srcJob weak #["-O2", "-fPIC", "-Wall", "-g0"] "cc"

extern_lib liblvplat pkg := do
  let o ← lvplat.o.fetch
  let name := nameToStaticLib "lvplat"
  buildStaticLib (pkg.staticLibDir / name) #[o]

/-- The implementation: every module under `CODE/Vi`. -/
@[default_target]
lean_lib CODE where
  roots := #[`CODE.Vi]
  globs := #[.andSubmodules `CODE.Vi]

/-- The specification statements (`SPEC/ViSpec`). -/
@[default_target]
lean_lib SPEC where
  roots := #[`SPEC.ViSpec]
  globs := #[.andSubmodules `SPEC.ViSpec]

/-- The proofs (`PROOF/ViProofs`). -/
@[default_target]
lean_lib PROOF where
  roots := #[`PROOF.ViProofs]
  globs := #[.andSubmodules `PROOF.ViProofs]

/-- The editor.  Installed as `ex` with the aliases vi, view, edit, vedit
    (selected by argv[0]). -/
@[default_target]
lean_exe ex where
  root := `CODE.Main
  moreLinkArgs := termLibArgs

/-- Recovery helper (port of exrecover.c): `exrecover -r` lists saved files,
    `exrecover dir file` writes the recovered text to stdout. -/
lean_exe exrecover where
  root := `CODE.ExrecoverMain
  moreLinkArgs := termLibArgs

/-- Preservation helper (port of expreserve.c): copies a temp file (stdin, or
    all of /var/tmp with an argument) into the preserve directory. -/
lean_exe expreserve where
  root := `CODE.ExpreserveMain
  moreLinkArgs := termLibArgs

/-- Differential-test driver of the regex engine. -/
lean_exe retest where
  root := `CODE.RegexTest
  moreLinkArgs := termLibArgs

/-- Equivalence test of the compiled line-table and strlen code against the
specifications (run by `SRC/scripts/proofs-check.sh`). -/
lean_exe implequiv where
  root := `Tests.ImplEquiv
  moreLinkArgs := termLibArgs
