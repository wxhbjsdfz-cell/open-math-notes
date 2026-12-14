"""Run the published checks for all five problems from one command."""
import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROBLEMS = ("A342729", "A363457", "MO-516096", "OPG-Pythagorean", "INTEGERS-A73-P2")
BFILES = ("b342729.txt", "b129912.txt", "b025487.txt", "b363457.txt", "b137550.txt")


def checks(name, full, data):
    """Yield commands relative to a problem directory, with no shell expansion."""
    args = ["tests/check.py"]
    if data and name in PROBLEMS[:3]:
        target = {"A342729": data / BFILES[0], "A363457": data,
                  "MO-516096": data / BFILES[-1]}[name]
        args += ["--oeis", str(target)]
    if name == "A363457" and full:
        args += ["--static", "--large"]
        if not data:
            args += ["--reference"]
    yield args
    if name == "A363457":
        yield ["tests/coefficients.py"]
        yield ["tests/binary_check.py", "--max-n", "100000000" if full else "100000"]
    if name == "MO-516096":
        yield ["tests/exhaustive.py", "--max-n", "10" if full else "8"]
    if name == "OPG-Pythagorean":
        yield ["tests/certify.py"] if full else ["tests/certify.py", "10"]
    if name != "A342729":
        yield ["tests/artifacts.py"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true",
                        help="include the largest rank, exhaustive and certificate runs")
    parser.add_argument("--lean", action="store_true",
                        help="also compile and replay the four Lean proof collections")
    parser.add_argument("--oeis", type=Path, metavar="DIR",
                        help="compare five user-supplied OEIS b-files with the reconstructions")
    opt = parser.parse_args()
    data = opt.oeis.resolve() if opt.oeis else None
    if data:
        missing = [s for s in BFILES if not (data / s).is_file()]
        if missing:
            parser.error("missing " + ", ".join(missing))
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUNBUFFERED="1")
    env.pop("PYTHONOPTIMIZE", None)
    for name in PROBLEMS:
        folder = ROOT / name
        for check in checks(name, opt.full, data):
            print(f"\n[{name}] python3 {shlex.join(check)}", flush=True)
            subprocess.run([sys.executable, *check], cwd=folder, env=env, check=True)
        if opt.lean and name != "A363457":
            print(f"\n[{name}] Lean 4.33.1 and fresh kernel replay", flush=True)
            subprocess.run(["sh", "formal/verify.sh", "--replay"],
                           cwd=folder, env=env, check=True)
    print("\nPASS all requested checks for five problems")


if __name__ == "__main__":
    main()
