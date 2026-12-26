"""Rebuild both proofs and their common formulation with a clean search path.

    lake env python -I -B verify.py --fresh
    python -I -B verify.py --portable PATH_TO_TOOLS --fresh

The script calls the official Lean tools and checks the axiom report.
"""
from __future__ import annotations
from argparse import ArgumentParser
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
from shutil import which
from tempfile import TemporaryDirectory
from time import monotonic
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
TRUSTED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "Strip6": [
        "Strip6.data_checked",
        "Strip6.packing_size",
        "Strip6.rect_size",
        "Strip6.gaps_size",
        "Strip6.copies_pack",
        "Strip6.copies_inside",
        "Strip6.copies_holes",
        "Strip6.generated_complete",
        "Strip6.candidates_eq",
        "Strip6.not_gap",
        "Strip6.make_plan",
        "Strip6.Plan.move",
        "Strip6.chunk_sound",
        "Strip6.ValidFor.combine",
        "Strip6.shift_valid",
        "Strip6.step_sound",
        "Strip6.start_snapshot",
        "Strip6.piece_step",
        "Strip6.snapshot_step",
        "Strip6.nonterminal_next",
        "Strip6.no_plan",
        "Strip6.lower_from_table",
        "Strip6.first_row",
        "Strip6.all_rows",
        "Strip6.lower",
        "Strip6.minimum",
        "Strip6.max_nets"
    ],
    "Cube12": [
        "Cube12.shapes_size",
        "Cube12.Fits.swap",
        "Cube12.places_legal",
        "Cube12.sites_length",
        "Cube12.exact_fits",
        "Cube12.score_slide",
        "Cube12.Stable.agree",
        "Cube12.goal_x",
        "Cube12.goal_y",
        "Cube12.extend_stable",
        "Cube12.stable_extend",
        "Cube12.visit_ok",
        "Cube12.check_sound",
        "Cube12.one_direction",
        "Cube12.four_checks",
        "Cube12.cover_2_2",
        "Cube12.cover_3_2",
        "Cube12.cover_4_2",
        "Cube12.cover_5_2",
        "Cube12.cover_6_2",
        "Cube12.cover_7_2",
        "Cube12.cover_2_3",
        "Cube12.cover_3_3",
        "Cube12.cover_4_3",
        "Cube12.cover_5_3",
        "Cube12.cover_6_3",
        "Cube12.cover_7_3",
        "Cube12.cover_2_4",
        "Cube12.cover_3_4",
        "Cube12.cover_4_4",
        "Cube12.cover_5_4",
        "Cube12.cover_6_4",
        "Cube12.cover_7_4",
        "Cube12.cover_2_5",
        "Cube12.cover_3_5",
        "Cube12.cover_4_5",
        "Cube12.cover_5_5",
        "Cube12.cover_6_5",
        "Cube12.cover_7_5",
        "Cube12.cover_2_6",
        "Cube12.cover_3_6",
        "Cube12.cover_4_6",
        "Cube12.cover_5_6",
        "Cube12.cover_6_6",
        "Cube12.cover_7_6",
        "Cube12.cover_7_7",
        "Cube12.cover_8_7",
        "Cube12.cover_8_8",
        "Cube12.cover_9_7",
        "Cube12.cover_9_8",
        "Cube12.cover_9_9",
        "Cube12.cover_10_7",
        "Cube12.cover_10_8",
        "Cube12.cover_10_9",
        "Cube12.cover_10_10",
        "Cube12.cover_11_7",
        "Cube12.cover_11_8",
        "Cube12.cover_11_9",
        "Cube12.cover_11_10",
        "Cube12.cover_11_11",
        "Cube12.cover_12_7",
        "Cube12.cover_12_8",
        "Cube12.cover_12_9",
        "Cube12.cover_12_10",
        "Cube12.cover_12_11",
        "Cube12.cover_12_12",
        "Cube12.cover_13_13",
        "Cube12.short_side",
        "Cube12.sevens",
        "Cube12.large",
        "Cube12.universal",
        "Cube12.twelve"
    ],
    "Sharp12": [
        "Cube12.legal_strip",
        "Cube12.sharp"
    ],
    "CubeNets": [
        "CubeNets.legal_iff",
        "CubeNets.packing_iff",
        "CubeNets.rectangle_eq",
        "CubeNets.attainable",
        "CubeNets.optimum",
        "CubeNets.upper",
        "CubeNets.strip",
        "CubeNets.max_nets",
        "CubeNets.sharp",
        "CubeNets.example_6_18",
        "CubeNets.paper"
    ]
}
CODE_FLAGS = re.compile(
    r'\b(?:sorry|admit|axiom|sorryAx|unsafe|partial|extern|implemented_by|run_cmd|'
    r'native_decide|macro|syntax|elab|simproc|initialize|attribute|opaque|IO|'
    r'reduceBool|reduceNat)\b|"')
IMPORT = re.compile(r"^import +([a-zA-Z0-9_.]+) *$", re.MULTILINE)
AXIOMS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")


def say(*xs):
    print(*xs, flush=True)


def check(ok, why):
    if not ok:
        raise RuntimeError(why)


def digest(f):
    return sha256(f.read_bytes()).hexdigest()


def date():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def plan():
    files = list(sorted(ROOT.glob("*.lean")))
    for folder in ("Strip6", "Cube12"):
        files.extend(sorted((ROOT / folder).rglob("*.lean")))
    names = {".".join(f.relative_to(ROOT).with_suffix("").parts): f for f in files}
    check(len(names) == len(files) == 55, "unexpected module count")
    hashes = {name: digest(f) for name, f in names.items()}
    expected_sources = (ROOT / "SOURCES.sha256").read_text(encoding="ascii").splitlines()
    check(sorted(expected_sources) == sorted(
        hashes[n] + "  " + f.relative_to(ROOT).as_posix() for n, f in names.items()),
        "source manifest mismatch (use original UTF-8 files with LF endings)")
    ordered = []
    visiting = set()

    def visit(name):
        if name in ordered:
            return
        check(name not in visiting, "import cycle at " + name)
        visiting.add(name)
        s = names[name].read_text(encoding="utf8")
        # Extra hygiene screen for these sources. The kernel and axiom
        # reports are authoritative. The input hashes identify the individual checked proofs.
        code = re.sub(r"(?s)/-.*?-/|--[^\n]*", "", s)
        flag = CODE_FLAGS.search(code)
        if flag:
            raise RuntimeError("inspect token " + flag.group() + " in " + name)
        if name in EXPECTED:
            check(re.findall(r"^#print axioms (\S+)", code, re.M) == EXPECTED[name],
                  "audit list changed in " + name)
        for dep in IMPORT.findall(code):
            if dep in names:
                visit(dep)
            else:
                check(dep == "Mathlib" or dep.startswith("Mathlib."),
                      "unexpected import " + dep)
        visiting.remove(name)
        ordered.append(name)

    visit("CubeNets")
    check(set(ordered) == set(names), "unreachable source files")
    return ordered, names, hashes


def environment(portable, build):
    env = os.environ.copy()
    if portable:
        root = portable.resolve()
        bindir = root / "lean-4.33.1-windows/bin"
        check((bindir / "lean.exe").is_file(), "missing portable toolchain")
        env["PATH"] = str(bindir) + os.pathsep + env["PATH"]
        math = root / "mathlib"
        paths = [math / ".lake/build/lib/lean"]
        paths.extend(sorted((math / ".lake/packages").glob("*/.lake/build/lib/lean")))
    else:
        paths = []
        for item in env.get("LEAN_PATH", "").split(os.pathsep):
            if item:
                d = Path(item).resolve()
                if d.is_dir() and d != (ROOT / ".lake/build/lib/lean").resolve():
                    paths.append(d)
    check(any((p / "Mathlib.olean").is_file() for p in paths),
          "compiled Mathlib not found. See README.md for setup.")
    for path in paths:
        for n in [s+suffix for s in EXPECTED for suffix in ("", ".olean")]:
            check(not (path / n).exists(), "stale project artifacts in search path")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *paths]))
    env["LEAN_NUM_THREADS"] = "1"
    if sys.platform == "win32":
        env.update(MIMALLOC_PURGE_DELAY="0", MIMALLOC_ARENA_EAGER_COMMIT="0",
                   MIMALLOC_EAGER_COMMIT="0", MIMALLOC_PURGE_DECOMMITS="1")
    return env


def audit(text, module):
    rows = []
    for line in text.splitlines():
        none = re.fullmatch(r"'([^']+)' does not depend on any axioms", line.strip())
        if none:
            rows.append((none.group(1), ""))
        else:
            rows.extend(AXIOMS.findall(line))
    check([name for name, _ in rows] == EXPECTED[module], "missing or reordered axiom tests")
    for name, deps in rows:
        unexpected = set(re.split(r",\s*", deps)) - TRUSTED if deps else set()
        check(not unexpected, "unexpected axioms for " + name + " " + str(unexpected))
    say("PASS axiom audit", len(rows), "declarations")


# Optional Windows resource guard for running the audit on a shared desktop.
import ctypes as ct


def memory():
    stats = (ct.c_uint64 * 8)()
    ct.c_uint32.from_buffer(stats).value = 64
    check(ct.windll.kernel32.GlobalMemoryStatusEx(ct.byref(stats)), "RAM probe failed")
    return stats[2] >> 20, stats[4] >> 20


def guarded_run(cmd, env, limit=5350, timeout=9000):
    from tempfile import TemporaryFile
    start_wait = monotonic()
    while min(memory()) < 1550 and monotonic() - start_wait < 120:
        from time import sleep
        sleep(2)
    check(min(memory()) >= 1300, "low available memory")
    start = monotonic()
    peak, low, trims = 0, 0, 0
    last_trim = -999
    with TemporaryFile() as sink:
        p = subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=sink, stderr=subprocess.STDOUT,
                             creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
        try:
            # Limit this child only. Leave other processes and system settings alone.
            memclass = ct.c_uint32(2)
            handle = ct.c_void_p(int(p._handle))
            ct.windll.kernel32.SetProcessInformation(handle, 0, ct.byref(memclass), 4)
            while p.poll() is None:
                try:
                    p.wait(timeout=0.8)
                except subprocess.TimeoutExpired:
                    pass
                if p.poll() is not None:
                    break
                stats = (ct.c_uint64 * 10)()
                ct.c_uint32.from_buffer(stats).value = 80
                if ct.windll.psapi.GetProcessMemoryInfo(ct.c_void_p(int(p._handle)),
                                                        ct.byref(stats), 80):
                    peak = max(peak, stats[9] >> 20)
                avail, commit = memory()
                age = monotonic() - last_trim
                if avail < 860 and commit > 1800 and peak > 1024 and trims < 64:
                    if age > 48 or (avail < 700 and age > 7):
                        if ct.windll.psapi.EmptyWorkingSet(handle):
                            trims += 1
                            last_trim = monotonic()
                            low = 0
                low = low + 1 if avail < 650 and monotonic() - last_trim > 0.8 else 0
                check(low < 3 and commit >= 1650 and peak <= limit,
                      f"RAM guard stopped this child process at {peak} MiB")
                check(monotonic() - start < timeout, "time limit")
        finally:
            if p.poll() is None:
                p.terminate()
                p.wait()
        sink.seek(0)
        say("Peak sampled private memory", peak, "MiB")
        return subprocess.CompletedProcess(cmd, p.returncode, sink.read().decode("utf8", "replace"))


def build_all(opts, temp):
    start = monotonic()
    tmp = Path(temp).resolve()
    check(not list(tmp.iterdir()), "build directory must start empty")
    say("Started", date())
    say("Joint audit of the sharp uniform bound and the strip optimum")
    say("Mathlib revision pinned in lakefile.toml", MATHLIB_REV)
    check(MATHLIB_REV in (ROOT / "lakefile.toml").read_text("utf8"), "pin mismatch")
    names, files, hashes = plan()
    say("Root CubeNets,", len(names), "local modules, Mathlib imports only")
    env = environment(opts.portable, tmp)

    def run(*cmd):
        exe = which(cmd[0], path=env["PATH"])
        check(exe is not None, "missing executable " + cmd[0])
        say("$", " ".join(map(str, cmd)).replace(str(tmp), "BUILD").replace("\\", "/"))
        clock = monotonic()
        if opts.guard:
            proc = guarded_run([exe, *cmd[1:]], env)
        else:
            proc = subprocess.run([exe, *cmd[1:]], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf8", errors="replace")
        if proc.stdout.strip():
            say(proc.stdout.rstrip().replace(str(tmp), "BUILD").replace(str(ROOT), "ROOT"))
        say("exit", proc.returncode, "in", round(monotonic() - clock, 2), "s", date())
        check(proc.returncode == 0, "command failed " + cmd[0])
        check("sorryAx" not in proc.stdout and "uses " + chr(96) + "sorry" not in proc.stdout,
              "admission detected")
        return proc.stdout

    version = run("lean", "--version")
    check("version 4.33.1," in version and LEAN_COMMIT in version,
          "unexpected Lean version or revision")
    for i, name in enumerate(names, 1):
        rel = files[name].relative_to(ROOT)
        out = tmp / rel.with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        check(not out.exists() and digest(files[name]) == hashes[name], "source or build changed")
        say(f"[{i}/{len(names)}]", hashes[name], rel.as_posix())
        result = run("lean", "-j", str(opts.jobs), "-s", "65536", "-T", "3000000",
                     "-o", str(out), rel.as_posix())
        check("warning:" not in result and "error:" not in result, "diagnostic in " + name)
        check(out.is_file(), "missing output for " + name)
        if name in EXPECTED:
            audit(result, name)
    say("PASS audited", sum(len(v) for v in EXPECTED.values()), "declarations in total")
    say("PASS clean build of all", len(names), "modules")
    if opts.fresh:
        result = run("leanchecker", "-v", "--fresh", "CubeNets")
        check("replaying CubeNets with --fresh" in result, "replay not confirmed")
        say("PASS fresh kernel replay of CubeNets with imports")
    check(all(digest(files[n]) == hashes[n] for n in names), "source changed during audit")
    say("PASS source hashes unchanged")
    say("PASS CubeNets.paper and CubeNets.max_nets", date(), round(monotonic() - start, 2), "s")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf8")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--portable", type=Path, help="portable tool and mathlib directory")
    parser.add_argument("--build-dir", type=Path, help="keep results in a new directory")
    parser.add_argument("--fresh", action="store_true", help="also run leanchecker --fresh")
    parser.add_argument("--jobs", type=int, default=1, help="threads per Lean process")
    parser.add_argument("--guard", action="store_true", help="apply a conservative Windows RAM guard")
    opts = parser.parse_args()
    check(not opts.guard or sys.platform == 'win32', "--guard is Windows-only")
    check(1 <= opts.jobs <= 64, "invalid --jobs")
    if opts.build_dir:
        opts.build_dir.mkdir(parents=True, exist_ok=False)
        build_all(opts, opts.build_dir)
    else:
        with TemporaryDirectory(prefix="cubenets-lean-") as folder:
            build_all(opts, folder)
