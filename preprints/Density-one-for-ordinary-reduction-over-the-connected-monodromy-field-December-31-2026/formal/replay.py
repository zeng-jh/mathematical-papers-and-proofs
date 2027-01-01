"""Replay both ordinary reduction targets with a pinned GLN workspace."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
VERSION = "5045d0056413266e57c625dcd7c365b10e377c52"
INVENTORY = "77d5cbea8a7c6d218f05ab9a78009d5153d306d891dedc453f526e28d4f21759"
TARGETS = (
    ("OrdinaryGeometry.connectedOrdinaryReduction", "OrdinaryGeometry.ConnectedOrdinaryReduction"),
    ("OrdinaryGeometry.potentialOrdinaryReduction", "OrdinaryGeometry.PotentialDensityOne"),
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def require(test, msg):
    if not test:
        raise SystemExit(msg)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gln", type=Path, default=HERE / "G", help="pinned GLN source root")
    parser.add_argument("--build", action="store_true", help="compile GLN imports first")
    args = parser.parse_args()
    gln = args.gln.resolve()
    require(gln.is_dir(), "See README.md for the pinned GLN checkout.")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_NUM_THREADS"] = "1"
    env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"

    def run(*cmd, source=None):
        proc = subprocess.run(cmd, input=source, cwd=gln, env=env, encoding="utf8",
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(proc.returncode == 0, proc.stdout)
        return proc.stdout.strip()

    inventory = HERE / "selection.json"
    require(digest(inventory) == INVENTORY, "Changed upstream inventory")
    for path, expected in json.loads(inventory.read_text("utf8")).items():
        file = gln / path
        require(file.is_file() and digest(file) == expected, "Missing or changed input: " + path)
    for pkg in json.loads((gln / "lake-manifest.json").read_text("utf8"))["packages"]:
        loc = gln / ".lake/packages" / pkg["name"]
        require(loc.is_dir() and run("git", "-C", str(loc), "rev-parse", "HEAD") == pkg["rev"],
                "Unexpected package revision: " + pkg["name"])
    version = run("lake", "env", "lean", "--version")
    require("version 4.34.1," in version and VERSION in version, "Incorrect compiler: " + version)
    print(version, flush=True)
    statement, proof = HERE / "Statement.lean", HERE / "Proof.lean"
    for file in (statement, proof):
        print(digest(file), file.name, flush=True)
    src = statement.read_text("utf8")
    roots = [s.split()[1] for s in src.splitlines()
             if s.startswith("import ") and not s.startswith("import Mathlib.")]
    if args.build:
        config = (gln / "lakefile.toml").read_text("utf8")
        original = 'weakLeanArgs = ["-j4"]'
        require(config.count(original) == 1, "Unexpected build configuration")
        limited = config.replace(original, 'weakLeanArgs = ["-j1", "-M20000"]')
        with tempfile.NamedTemporaryFile(mode="w", dir=gln, prefix="lake.replay.",
                                         suffix=".toml", encoding="utf8", delete=False) as out:
            out.write(limited)
        try:
            subprocess.run(["lake", "-f", out.name, "-q", "--log-level=info", "build",
                            *["+" + name + ":olean" for name in roots]],
                           cwd=gln, env=env, check=True)
        finally:
            Path(out.name).unlink()

    src += "\n" + proof.read_text("utf8") + "\n"
    for theorem, goal in TARGETS:
        src += f"example : {goal} := {theorem}\n#print axioms {theorem}\n"
    result = run("lake", "env", "lean", "-j1", "-M20000", "-DwarningAsError=true",
                 "--stdin", source=src)
    lines = result.splitlines()
    require(len(lines) == len(TARGETS), "Unexpected Lean output:\n" + result)
    for (theorem, goal), line in zip(TARGETS, lines):
        match = re.fullmatch("'" + re.escape(theorem) + r"' depends on axioms: \[([^\]]*)\]", line)
        require(match and set(match.group(1).split(", ")) <= ALLOWED, "Unexpected output: " + line)
        print(line)
        print(f"PASS  {theorem} : {goal}")


if __name__ == "__main__":
    main()
