# Adding or revising a preprint

[Home](README.md) · [Manuscript map](CONTENTS.md) · [History](history.md)

## Directory and files

Name the directory `preprints/Descriptive-title-Month-Day-Year/` using the manuscript title and original date. Show the date on the title page and omit revision numbers. Record revisions in Git and the collection history. Internal project identifiers do not belong in titles, directory names, headers, footers, citations or PDF metadata.

- Give the directory a `README.md` with a linked title, author, date, AI disclosure, BibTeX citation, build command and status.
- Include `paper.pdf` and `paper.md`. Keep the LaTeX entry point at `build/main.tex`, the section sources under `build/sections/`, the acknowledgments in `build/acknowledgments.tex` and the references in `build/references.tex`.
- State the question in `Problem.md`. Explain the scope of any checks and remaining gaps in `REVIEW.md`. Use `result.json` for machine-readable metadata.
- Include checked sources, dependency pins, a replay script and the original report in `formal/` only when available. Keep supplementary finite calculations with a checker in `certificates/`. Preserve exact identifiers in machine-verifiable evidence.
- Include every distributed file except the manifest itself in `SHA256SUMS.txt`. Hash the published bytes with SHA-256. Use relative paths with forward slashes.

## Verification and release

From a paper’s `build/` directory, run `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex`. Inspect the result before updating the parent directory’s `paper.pdf`. Verify titles, dates, status, references and attribution in both reading formats.

Update the manuscript map, overview, formal proof index and history. Run `python -B check.py` in the repository root and repeat the check on a clean checkout. Use the per-paper replay instructions to recompile a formal proof. A successful catalogue check establishes file integrity only.

Keep the earlier version available through Git. Explain a mathematical correction in the new version and link its predecessor. Mark a withdrawal prominently and specify the problem with the argument. Human review, a Lean check and priority are separate questions. Do not assign a completed verification label to an unfinished proof.

## Publishing the website

GitHub Pages serves the [preprint website](https://zeng-jh.github.io/mathematical-papers-and-proofs/) from the [docs directory](docs/) on the main branch. Keep each article's short URL stable when revising a title or moving source files.

1. For a new preprint, add a record to [build_site.py](build_site.py), include a matching SVG in [assets](docs/assets/) and update the verification list. Check the theorem summary, page count, links and scope against the paper.
2. Run `python -B build_site.py` from the repository root. This refreshes the abstracts, PDF copies, citations, article pages and sitemap. It leaves the Google ownership file in place.
3. Run `python -B build_site.py --check` and `python -B check.py`. Preview the site, inspect the changes and publish the source and generated files together.
