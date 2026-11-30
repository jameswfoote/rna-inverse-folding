"""Recheck the proof sources in a fresh directory, reporting actual axiom sets."""
import argparse
import os
import gzip
from itertools import permutations
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LIB = Path(".lake/build/lib/lean")
HALL = Path("Mathlib/Combinatorics/Hall/Finite")
MODULES = [
    "Folding", "IntervalCertificate", "Witness93", "Construction", "WitnessIdentity",
    "ClauseBlocks", "Geometry", "GeometryBridge", "GeometryWitness93", "Soundness", "BoundaryCase", "Saturated",
    "Flow", "FlowHall", "TransferBridge", "BlockExtraction", "GapCharge", "Heights",
    "CompressedCertificate", "Isolation", "ReductionSize", "IsolationSaturation", "Regions", "GateCNF", "GateData", "GateRivals",
    "GateRivalData", "GatePhysical", "GatePhysicalBridge", "GateDecision", "GateDesign93", "GateExtension", "GateDecode",
]

def run(args, *, env, cwd=ROOT):
    proc = subprocess.run(list(map(str,args)), cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    print(proc.stdout, end="", flush=True)
    proc.check_returncode()
    if "sorryAx" in proc.stdout:
        raise RuntimeError("proof depends on an admitted statement")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--also-finite", action="store_true",
                        help="also check the Hamming scores and six interval certificates")
    args = parser.parse_args()
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    packages = Path(os.environ.get("RNA_LEAN_PACKAGES", ROOT/".lake/packages")).resolve()
    if not lean or not (packages/"mathlib").is_dir():
        raise SystemExit("Install the pinned toolchain and fetch the Mathlib cache first (see README.md).")
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    if "(version 4.25.2," not in version:
        raise RuntimeError("different Lean version: "+version)
    print(version, flush=True)
    mathlib = packages/"mathlib"
    revision = subprocess.check_output(["git","-C",mathlib,"rev-parse","HEAD"], text=True).strip()
    if revision != "c98ae54af00eaefe79c51b2b278361ca94e59bfb":
        raise RuntimeError("different Mathlib revision: "+revision)
    print("mathlib",revision,flush=True)
    with tempfile.TemporaryDirectory(prefix="rna-replay-") as temp:
        build=Path(temp)
        # Recompile Hall.Finite from the locked source in a temporary overlay.
        target=HALL.parent
        (build/target).mkdir(parents=True)
        for prefix in (target.parents[1],target.parent,target):
            source=mathlib/LIB/prefix
            if source.is_dir():
                for entry in source.iterdir():
                    dest=build/prefix/entry.name
                    if not dest.exists() and not entry.name.startswith("Finite."):
                        dest.symlink_to(entry)
        dirs=[build,*sorted(x/LIB for x in packages.iterdir() if (x/LIB).is_dir())]
        env={**os.environ,"LEAN_PATH":os.pathsep.join(map(str,dirs))}
        def compile(name,root=ROOT):
            print(f"Checking {name}",flush=True)
            run([lean,"-DwarningAsError=true","--root="+str(root),"-o",
                 build/(str(name)+".olean"),root/(str(name)+".lean")],env=env)
        compile(HALL,mathlib)
        for name in MODULES: compile(name)
        print("Checking the serialized gate refutation",flush=True)
        cnf=build/"Gate93.cnf"
        run([lean,"--run","EmitGate.lean",cnf],env=env)
        run([lean,"--run","GateLRAT.lean","--canonical",cnf,ROOT/"Gate93.lean.lrat"],env=env)
        if args.also_finite:
            cxx=os.environ.get("CXX","c++")
            run([cxx,"-O3","-std=c++17","-Wall","-Wextra","-pedantic","SixHamming.cpp",
                 "-o",build/"hamming"],env=env)
            run([build/"hamming","Witness93.lean"],env=env)
            run([cxx,"-O3","-std=c++17","-Wall","-Wextra","-pedantic","SixCertificate.cpp",
                 "-o",build/"upper"],env=env)
            for order in permutations([900,1500,2100]):
                heights=[str(h) for h in order]
                filename="-".join(heights)+".hcert.gz"
                with gzip.open(ROOT/filename,"rb") as f:
                    checked=subprocess.run([build/"upper",*heights],input=f.read(),
                                           check=True,stdout=subprocess.PIPE,env=env)
                print(checked.stdout.decode(),end="",flush=True)
    print("Replay complete.",flush=True)

if __name__=="__main__": main()
