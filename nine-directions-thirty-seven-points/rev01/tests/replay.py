"""Run the nine-direction finite check. No certificate is overwritten."""
import argparse
from pathlib import Path
import subprocess
import sys
import platform
import sympy

t = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--full", action="store_true", help="regenerate the two raw lists and enumerate all E6 squares")
args = p.parse_args()
if not __debug__ or sys.version_info < (3,10):
    raise SystemExit("Use Python 3.10+ with assertions enabled.")
print("Python",platform.python_version(),"SymPy",sympy.__version__)
def run(name,*args):
    print("RUN",name,*args,flush=True)
    subprocess.run([sys.executable,"-B",str(t/name),*args],check=True,cwd=t)
if args.full:
    run("eliminate.py")
    run("census.py")
else:
    print("Quick mode uses the supplied raw and E6 tables.")
    run("eliminate.py","--quick")
for name in ("routing.py","independent.py","ledger.py"):
    run(name)
print("Finite checks passed. No proof assistant invoked.")
