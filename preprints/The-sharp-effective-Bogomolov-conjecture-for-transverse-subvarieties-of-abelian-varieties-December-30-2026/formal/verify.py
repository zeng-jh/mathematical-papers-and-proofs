"""Replay the four coordinate theorems with Lean and the archived Lake pins."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = [
    ("Research.general_gv2", "Research.General"),
    ("Research.main_result", "Research.Target"),
    ("Research.surface_curve", "Research.Surface"),
    ("Research.elliptic_square", "Research.EllipticSquare"),
]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=HERE,
                        help="Use a prepared Lake workspace with the same pins")
    root = parser.parse_args().workspace.resolve()
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        require((root/name).read_text("utf8") == (HERE/name).read_text("utf8"),
                "Different workspace pin in " + name)
    lake = shutil.which("lake")
    require(lake, "Put elan's bin directory on PATH first.")

    def lean(arg, source=b""):
        proc = subprocess.run([lake, "env", "lean", arg], cwd=root, input=source,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = proc.stdout.decode("utf8").strip()
        if proc.returncode:
            raise SystemExit(output or "Lean failed")
        return output

    claims = json.loads((HERE/"Claims.json").read_bytes())
    require([(t["name"], t["proposition"]) for t in claims["targets"]] == TARGETS,
            "The declared targets have changed")
    receipt = json.loads((HERE/"Receipt.json").read_bytes())
    require(receipt["exit"] == 0, "Original check failed")
    version = lean("--version")
    release = (HERE/"lean-toolchain").read_text().strip().split(":v")[-1]
    require("version " + release + "," in version, "Expected Lean " + release)
    print(version, flush=True)
    pkgs = json.loads((HERE/"lake-manifest.json").read_bytes())["packages"]
    print("mathlib", next(p["rev"] for p in pkgs if p["name"] == "mathlib"), flush=True)

    source = ""
    for name in ("Statement.lean", "Proof.lean"):
        data = (HERE/name).read_bytes()
        print(hashlib.sha256(data).hexdigest(), name, flush=True)
        source += data.decode("utf-8-sig") + "\n\n"
    for name, prop in TARGETS:
        source += (f"example : Prop := {prop}\n"
                   f"example : {prop} := @{name}\n"
                   f"#print axioms {name}\n")
    data = source.encode("utf8")
    require(hashlib.sha256(data).hexdigest() == receipt["script"],
            "The combined Lean script differs from the original check")
    output = lean("--stdin", data)
    print(output, flush=True)
    lines = output.splitlines()
    require(len(lines) == len(TARGETS), "Unexpected diagnostics or missing reports")
    for (name, prop), line in zip(TARGETS, lines):
        match = re.fullmatch(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", line)
        require(match, "Missing axiom report for " + name)
        axioms = [a.strip() for a in match[1].split(",")]
        require(set(axioms) <= STANDARD and sorted(axioms) == receipt["axioms"][name],
                "Unexpected axiom dependencies for " + name)
    for name, prop in TARGETS:
        print(f"PASS  {name} : {prop}")


if __name__ == "__main__":
    main()
