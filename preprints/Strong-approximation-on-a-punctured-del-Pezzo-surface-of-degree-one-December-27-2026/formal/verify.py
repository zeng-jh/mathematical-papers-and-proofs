"""Recompile the R04a statement and proof in one Lean module. Python 3.9+."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAMES = ("smoothFibreEscape", "critical_family", "criticalInvolutionFamilies",
         "secondPointExistence", "main_result")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=HERE,
                        help="Use an already prepared Lake workspace with the identical pins")
    root = parser.parse_args().workspace.resolve()
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        if (root/name).read_text("utf8") != (HERE/name).read_text("utf8"):
            raise SystemExit("Lake workspace differs in " + name)
    lake = shutil.which("lake")
    if lake is None:
        raise SystemExit("Put elan's bin directory on PATH first.")
    def lean(arg):
        proc = subprocess.run([lake, "env", "lean", arg], cwd=root,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf8", errors="replace")
        if proc.returncode:
            raise SystemExit(proc.stdout or "Lean failed")
        return proc.stdout.strip()

    version = lean("--version")
    target = (HERE/"lean-toolchain").read_text().strip().split(":v")[-1]
    if "version " + target + "," not in version:
        raise SystemExit("Expected Lean " + target + " but got " + version)
    print(version, flush=True)
    pkgs = json.loads((HERE/"lake-manifest.json").read_text("utf8"))["packages"]
    print("mathlib", next(p["rev"] for p in pkgs if p["name"] == "mathlib"), flush=True)
    inputs = []
    for name in ("Statement.lean", "Proof.lean"):
        data = (HERE/name).read_bytes()
        print(hashlib.sha256(data).hexdigest(), name, flush=True)
        inputs.append(data.decode("utf8"))
    inputs.extend(["example : Research.CriticalInvolutionFamilies := Research.criticalInvolutionFamilies",
                   "example : Research.SecondPointExistence := Research.secondPointExistence",
                   "example : Research.Target := Research.main_result"])
    inputs.extend("#print axioms Research." + n for n in NAMES)
    with tempfile.TemporaryDirectory(prefix="R04a-") as tmp:
        module = Path(tmp)/"CheckResearch.lean"
        module.write_bytes(("\n\n".join(inputs) + "\n").encode("utf8"))
        output = lean(str(module))
    print(output, flush=True)
    if len(output.splitlines()) != len(NAMES):
        raise SystemExit("Unexpected compiler diagnostics or missing axiom reports")
    for n in NAMES:
        reports = re.findall(r"'Research\." + re.escape(n) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
        if len(reports) != 1 or not {s.strip() for s in reports[0].split(",")} <= AXIOMS:
            raise SystemExit("Missing or unexpected axiom report for Research." + n)
    print("PASS  Research.main_result : Research.Target")


if __name__ == "__main__":
    main()
