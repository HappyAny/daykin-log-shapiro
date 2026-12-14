"""Run the Lean kernel against previously built Lake dependencies, read-only."""
import argparse
from pathlib import Path
import subprocess
import json
import sys
import os

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--packages", type=Path, default=root/".lake/packages")
args = parser.parse_args()
out = root/".lake/verification"
out.mkdir(exist_ok=True, parents=True)
paths = [str(out)]
for package in json.loads((root/"lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
    repo = (args.packages / package["name"]).resolve()
    if not (repo/".lake/build/lib/lean").is_dir() and package["name"] == "mathlib":
        sys.exit("Missing Mathlib objects. Run 'lake exe cache get' first.")
    rev = subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD"],text=True).strip()
    if rev != package["rev"]:
        sys.exit(f'Wrong revision for {package["name"]}. Expected {package["rev"]}.')
    paths.append(str(repo/".lake/build/lib/lean"))
env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
def lean(*args):
    result = subprocess.run(["lean", *args], cwd=root, env=env, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout,end="",flush=True)
    result.check_returncode()
    return result.stdout

version = lean("--version")
expected = (root/"lean-toolchain").read_text(encoding="utf-8").strip().split(":v")[-1]
if f"version {expected}," not in version:
    sys.exit("Wrong Lean version.")
log = ""
for module in ["Scalar", "Certificate", "LocalBound", "LogShapiro", "PowerScalar", "Power", "Tangent", "Blocks", "Threshold", "Example"]:
    print(f"Checking {module}.lean",flush=True)
    log += lean("-j1","-o",str(out/(module+".olean")),module+".lean")
checks = [x for x in log.splitlines() if "depends on axioms:" in x]
if ("sorryAx" in log or len(checks) != 29 or
        any(not line.endswith("[propext, Classical.choice, Quot.sound]") for line in checks)):
    sys.exit("Unexpected axiom report. Review the Lean output.")
print("All 29 axiom reports match the expected set.")
