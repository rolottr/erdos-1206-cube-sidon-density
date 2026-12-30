"""Recompute the finite certificates and calibrations in an isolated copy."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


PACKETS = Path(__file__).resolve().parent / "packets"
NAMES = ("1206-orbit", "smooth", "1206-local", "1206-thinning", "1206-euler", "1206-bands")


def run(script, *args, status=0, marker=None):
    proc = subprocess.run([sys.executable, str(script), *args], capture_output=True, text=True)
    if proc.returncode != status or (marker and marker not in proc.stdout):
        raise SystemExit(f"{script.parent.name} {args} exited {proc.returncode}\n"
                         f"{proc.stdout}{proc.stderr}")
    return proc.stdout


def check(directory):
    name = directory.name
    script = directory / "verify.py"
    manifest = directory / "constants.json"
    expected = json.loads(manifest.read_text())
    manifest.unlink()
    if name == "smooth":
        run(script, "--self-test", marker="CONTROL_OK")
        actual = json.loads(run(script, "--constants"))
        print(run(script, marker="RESULT: PASS").strip())
    else:
        run(script, "--self-test", status=10, marker="VIOLATION:")
        run(script, "--self-test", "--control", marker="CONTROL_OK")
        output = run(script, "--constants")
        actual = json.loads(manifest.read_text())
        if name == "1206-orbit":
            print(output.strip())
    if actual != expected:
        raise SystemExit(f"{name}: constants or script digest changed\n{actual}")
    proof = (directory / "proof.md").read_text(encoding="utf-8")
    for key, value in re.findall(r"<!-- const:(\w+) -->(.*?)<!-- /const -->", proof):
        if str(actual["constants"][key]) != value:
            raise SystemExit(f"{name}: stale value of {key} in proof.md")
    print(f"PASS {name} (constants, planted faults and controls)")


def main():
    with tempfile.TemporaryDirectory() as work:
        for name in NAMES:
            shutil.copytree(PACKETS / name, Path(work) / name)
        for name in NAMES:
            check(Path(work) / name)


if __name__ == "__main__":
    main()
