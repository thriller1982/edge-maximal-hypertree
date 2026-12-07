"""Dependency-free Windows driver for the same Lean and Python checks as verify.sh."""
from __future__ import annotations
import ctypes
from ctypes import wintypes
from hashlib import file_digest
import os
from pathlib import Path
import re
import subprocess
import sys
import time

MODULES = ("StatementModel Model Reversal Locality Locate Wedge Budget WeightedBudget Nonisolated "
           "GraphCount ShadowCount WedgeGraph Components ComponentSize PairSets "
           "LocalAccount GlobalAccount Main ModelAudit LinearGraph LinearBudget "
           "LinearLocal ExactGraph LinearMain Audit").split()
TESTS = ("wedge_budget threshold_weights linear_error portal_nowrap completion_audit "
         "role_certificate sphere_audit stability_audit clipped_weights diagonal_audit").split()
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class Memory(ctypes.Structure):
    _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD)] + [
        (name, ctypes.c_size_t) for name in
        ("PeakWorkingSetSize WorkingSetSize QuotaPeakPagedPoolUsage "
         "QuotaPagedPoolUsage QuotaPeakNonPagedPoolUsage QuotaNonPagedPoolUsage "
         "PagefileUsage PeakPagefileUsage").split()]


def sha256(path: Path) -> str:
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def check_manifest(root: Path) -> None:
    seen = set()
    for line in (root / "SHA256SUMS.txt").read_text(encoding="utf-8").splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not m:
            raise ValueError(f"Invalid manifest line: {line}")
        digest, filename = m.groups()
        rel = Path(filename)
        path = (root / rel).resolve()
        if not path.is_relative_to(root) or rel in seen or rel.is_absolute():
            raise ValueError(f"Unsafe or repeated manifest path: {filename}")
        seen.add(rel)
        if not path.is_file() or sha256(path) != digest:
            raise ValueError(f"SHA256 mismatch or missing: {filename}")
    if not seen:
        raise ValueError("Empty SHA256 manifest")
    print(f"Verified {len(seen)} SHA256 entries", flush=True)


def lean_module(lean: str, root: Path, work: Path, name: str, env: dict) -> str:
    get_memory = ctypes.WinDLL("psapi", use_last_error=True).GetProcessMemoryInfo
    get_memory.argtypes = [wintypes.HANDLE, ctypes.POINTER(Memory), wintypes.DWORD]
    get_memory.restype = wintypes.BOOL
    begin = time.monotonic()
    peak = 0
    with (work / f"{name}.txt").open("wb") as log:
        with subprocess.Popen(
            [lean, "-j1", "-M768", "--trust=0", f"--root={root / 'Lean'}", "-o",
             str(work / f"{name}.olean"), str(root / "Lean" / f"{name}.lean")],
            cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT,
        ) as process:
            while True:
                data = Memory()
                data.cb = ctypes.sizeof(data)
                if get_memory(wintypes.HANDLE(int(process._handle)), ctypes.byref(data), data.cb):
                    peak = max(peak, data.PeakWorkingSetSize)
                if process.poll() is not None:
                    break
                time.sleep(0.05)
            code = process.returncode
    output = (work / f"{name}.txt").read_text(encoding="utf-8")
    if output:
        print(output, end="" if output.endswith("\n") else "\n", flush=True)
    print(f"module={name} seconds={time.monotonic()-begin:.3f} "
          f"peak_rss_kib={peak//1024 if peak else 'unavailable'}", flush=True)
    if code or re.search(r"(?m)(^|: )error:", output):
        raise RuntimeError(f"Lean failed for {name} (exit {code})")
    return output


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    lean = str(Path(sys.argv[1]).resolve(strict=True))
    work = Path(sys.argv[2]).resolve(strict=True)
    if any(work.iterdir()):
        raise RuntimeError("Lean working directory is not empty")
    check_manifest(root)
    env = dict(os.environ, LEAN_PATH=str(work), PYTHONDONTWRITEBYTECODE="1")
    env.pop("LEAN_SRC_PATH", None)
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    print(version, flush=True)
    if re.match(r"^Lean \(version 4\.35\.0-rc2,", version) is None:
        raise RuntimeError("Lean must be exactly 4.35.0-rc2")
    print(f"Python {sys.version.split()[0]} (standard library only)", flush=True)
    modules = MODULES + (root / ".upper-modules").read_text(encoding="utf-8").split()
    actual = {p.stem for p in (root / "Lean").glob("*.lean")}
    if len(modules) != 96 or len(set(modules)) != 96 or set(modules) != actual:
        raise RuntimeError("Module list does not match the expected 96 sources")
    previous = {"Init"}
    for name in modules:
        source = (root / "Lean" / f"{name}.lean").read_text(encoding="utf-8")
        source = re.sub(r"/-.*?-/", "", source, flags=re.S)
        source = re.sub(r"(?m)--[^\n]*", "", source)
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|partial)\b", source):
            raise ValueError(f"Forbidden declaration or tactic: {name}")
        imports = {i for line in re.findall(r"(?m)^\s*(?:public )?import[ \t]+([^\n]+)", source) for i in line.split()}
        if not imports <= previous:
            raise ValueError(f"Unexpected imports in {name}: {imports - previous}")
        previous.add(name)
    print("Checked 96 Lean sources for allowed imports and declarations", flush=True)
    audit = "".join(
        output for name in modules
        if (output := lean_module(lean, root, work, name, env)) is not None
        and name in {"Audit", "UpperAudit"}
    )
    entries = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)$", audit, re.M)
    if len(entries) != 131 or any(
        {a.strip() for a in names.split(",") if a.strip()} - AXIOMS for _, names in entries
    ):
        raise RuntimeError("Axiom audit count or allowlist mismatch")
    print(f"Verified {len(entries)} axiom entries", flush=True)
    test_launcher = ("import runpy, sys; sys.path.insert(0, sys.argv[1]);"
                     "script=sys.argv[2]; sys.argv=[script]; runpy.run_path(script, run_name='__main__')")
    for test in TESTS:
        print(f"Independent test: {test}.py", flush=True)
        subprocess.run(
            [sys.executable, "-X", "utf8", "-B", "-c", test_launcher,
             str(root / "tests"), str(root / "tests" / f"{test}.py")],
            cwd=root, env=env, check=True,
        )
    print("WINDOWS VERIFY: PASS (96 modules, 131 axiom entries, 10 independent test suites)", flush=True)


if __name__ == "__main__":
    main()
