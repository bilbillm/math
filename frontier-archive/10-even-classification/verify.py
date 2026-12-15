"""Replay the separately frozen proof artifact; no network or package installation."""
from pathlib import Path
import hashlib
from importlib.metadata import version
import subprocess
import sys

base = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Do not disable Python assertions.")
for package, expect in (("numpy", "2.3.5"), ("python-flint", "0.9.0")):
    if version(package) != expect:
        raise SystemExit(f"Expected {package}=={expect}")
for line in (base / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
    h, name = line.split("  ", 1)
    path = base / name
    if path.is_symlink() or not path.resolve().is_relative_to(base):
        raise SystemExit(f"Unexpected path: {name}")
    if hashlib.sha256(path.read_bytes()).hexdigest() != h:
        raise SystemExit(f"Checksum mismatch: {name}")
print("File checks passed; running the exact checker.", flush=True)

for folder,name,log in [
    (base / "exceptions", "check.py", base / "exceptions" / "check.log"),
    (base / "all", "all_even.py", base / "all.log"),
]:
    cmd = [sys.executable, "-I", "-B", "-u", str(folder / name)]
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True, encoding="utf-8")
    got = []
    for line in proc.stdout:
        got.append(line)
        print(line, end="", flush=True)
    if proc.wait():
        raise SystemExit("Checker exited with an error")
    if "".join(got).splitlines() != log.read_text(encoding="utf-8").splitlines():
        raise SystemExit("The transcript differs; inspect the exact checker output.")
print("PASS exact replays and file checks")
