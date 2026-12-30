"""Audit the local catalogue and per-problem snapshots without running proof code."""
import hashlib
import json
from pathlib import Path
import re
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parent


def inside(root, name):
    path = (root/name).resolve()
    if not path.is_relative_to(root) or not path.exists():
        raise ValueError(f"{name} missing or outside {root.name}")
    return path


def check_links(doc):
    for ref in re.findall(r"\]\(([^)\n]+)\)", doc.read_text("utf8")):
        if ref.startswith(("https://", "http://", "#")):
            continue
        name, _, anchor = unquote(ref.strip("<>")).partition("#")
        target = inside(ROOT, doc.parent/name)
        if re.fullmatch("L[0-9]+", anchor):
            if not 0 < int(anchor[1:]) <= len(target.read_bytes().splitlines()):
                raise ValueError(f"Bad line reference {ref} in {doc}")


def check_result(folder, catalogue):
    record = json.loads((folder/"result.json").read_text("utf8"))
    code = record["id"]
    if code != folder.name or f"(preprints/{code}/README.md)" not in catalogue:
        raise ValueError(f"Missing catalogue entry or wrong folder for {code}")
    sums = inside(folder, record["checksums"])
    seen = set()
    for line in sums.read_text("utf8").splitlines():
        digest, name = line.split("  ", 1)
        file = inside(folder, name)
        if file in seen or hashlib.sha256(file.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Duplicate or changed file in {code}: {name}")
        seen.add(file)
    for name in ["README.md", "result.json", record["problem"], record["review"],
                 *record["paper"].values()]:
        if inside(folder, name) not in seen:
            raise ValueError(f"Missing checksum in {code}: {name}")
    formal = record.get("formal", {})
    if formal.get("checked"):
        for key in ("statement", "proof", "lockfile", "report", "replay"):
            if inside(folder, formal[key]) not in seen:
                raise ValueError(f"Missing checked file in {code}: {key}")
        report = (folder/formal["report"]).read_text("utf8")
        for key in ("statement", "proof"):
            digest = hashlib.sha256((folder/formal[key]).read_bytes()).hexdigest()
            if digest not in report:
                raise ValueError(f"Stale {key} digest in {code} verification report")
        if f"PASS  {formal['theorem']} : {formal['proposition']}" not in report:
            raise ValueError(f"Missing replay result in {code}")
    for rel in ["build/main.tex", "paper.md", "paper.pdf"]:
        if inside(folder, rel) not in seen:
            raise ValueError(f"Unrecorded manuscript file {rel}")
    tex = folder / "build"
    for src in tex.rglob("*.tex"):
        if src not in seen:
            raise ValueError(f"Unrecorded TeX source {src}")
        for key in re.findall(r"\\input\{([^}]+)\}", src.read_text("utf8")):
            if inside(tex, key if key.endswith(".tex") else key + ".tex") not in seen:
                raise ValueError(f"Missing TeX input {key}")
    if not (folder/"paper.pdf").read_bytes().startswith(b"%PDF-"):
        raise ValueError(f"Invalid PDF header in {code}")
    for path in seen:
        if path.suffix == ".md":
            check_links(path)
    print(f"{code} v{record['version']}  {len(seen)} checksums match")


def main():
    for path in [*ROOT.glob("*.md"), *(ROOT/"lean").glob("*.md")]:
        check_links(path)
    catalogue = (ROOT/"CONTENTS.md").read_text("utf8")
    folders = sorted(p for p in (ROOT/"preprints").iterdir() if p.is_dir())
    if not folders:
        raise ValueError("No manuscripts found")
    for folder in folders:
        check_result(folder, catalogue)
    print("Catalogue links and recorded file digests agree. No proofs were run.")


if __name__ == "__main__":
    main()
