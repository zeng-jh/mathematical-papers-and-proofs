# Mathematical Papers and Proofs

**[Visit the preprint website](https://zeng-jh.github.io/mathematical-papers-and-proofs/)** · [All citations](https://zeng-jh.github.io/mathematical-papers-and-proofs/papers.bib)

A collection of mathematical preprints by **Jinhong Zeng**, with LaTeX sources, verification records and supporting proof files. The manuscripts and proposed arguments were generated with AI. Each record explains which statements Lean has verified and which steps remain outside the check.

## Navigating the collection

- Read the [overview](overview.pdf) for a one-page guide to the three problems.
- Use the [manuscript map](CONTENTS.md) to compare abstracts and verification status.
- Browse [preprints](preprints/) for each paper’s PDF, Markdown text, source, citation and build instructions.
- See the [Lean proof index](lean/README.md) for the checked statements and replay instructions.
- Consult the [history](history.md) for revisions and the [submission guide](GUIDE.md) for the file layout.

## Manuscripts

**[The sharp effective Bogomolov conjecture for transverse subvarieties of abelian varieties](preprints/The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026/paper.pdf)**<br>
The preprint gives a proposed proof with no logarithmic loss and explains why the exponent is optimal. Lean checks [the coordinate bound and three corollaries](preprints/The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026/formal/README.md). [Paper page](https://zeng-jh.github.io/mathematical-papers-and-proofs/sharp-effective-bogomolov/) · [Repository files](preprints/The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026/README.md)

**[Strong approximation on a punctured del Pezzo surface of degree one](preprints/Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026/paper.pdf)**<br>
Lean checks the coordinate theorem. Section 7 explains the geometric and adelic identifications outside that check. [Paper page](https://zeng-jh.github.io/mathematical-papers-and-proofs/strong-approximation-del-pezzo/) · [Repository files](preprints/Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026/README.md)

**[Smooth reduction of the affine period-nine quotient](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/paper.pdf)**<br>
Algebraic theorem checked in Lean. Nine chart certificates are available. [Paper page](https://zeng-jh.github.io/mathematical-papers-and-proofs/period-nine-quotient/) · [Repository files](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/README.md)

## Verification and attribution

Run `python -B check.py` to check internal links, recorded hashes and formal report references. The command does not compile Lean. Each preprint identifies its mathematical scope and any steps still outside its formal statement.

The catalogue and typesetting follow the organization of [OpenAI’s mathematics collection](https://github.com/openai/math). This independent collection makes no claim of affiliation, endorsement or priority. For a citation, use the BibTeX entry in the individual preprint directory.
