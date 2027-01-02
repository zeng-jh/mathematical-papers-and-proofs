# [Density one for ordinary reduction over the connected monodromy field](paper.pdf)

**Author**  Jinhong Zeng<br>
**Date**  December 31, 2026 · Revised January 2, 2027<br>
**Disclosure**  AI-generated preprint<br>
**Status**  Theorem 1.1 verified in Lean 4.34.1. The septic application in Corollary 1.2 is outside the formal check. Human peer review remains open.

[PDF](paper.pdf) · [Markdown](paper.md) · [LaTeX](build/main.tex) · [Question](Problem.md) · [Lean proof](formal/Proof.lean#L13145) · [Replay](formal/README.md) · [Review](REVIEW.md) · [Sources](SOURCES.md) · [Metadata](result.json) · [Checksums](SHA256SUMS.txt)

## Serre’s ordinary reduction conjecture

Serre’s conjecture asks whether an abelian variety over a number field has good ordinary reduction at a density-one set of places after a single finite extension. Theorem 1.1 specifies such an extension.

Let $A/K$ be a positive-dimensional abelian variety over a number field. Take the connected monodromy field $F$ defined by the 101-adic Tate representation. Among **all** finite places of $F$ of norm at most $x$, the number where $A_F$ fails to have good ordinary reduction is $o(x/\log x)$. The good ordinary places have both natural and Dirichlet density one over this single field.

The [arithmetic reduction](build/sections/02_descent.tex) compares primes near $e^{kT}$ with primes near $e^T$. The [concentration argument](build/sections/05_concentration.tex) separates the test labels from the marking used in the [comparison](build/sections/06_transfer.tex). [Appendix B](build/sections/09_formal.tex) explains how the proof in Lean implements the result.

## Citation

```bibtex
@misc{Zeng2026OrdinaryReduction,
  author = {Zeng, Jinhong},
  title = {{Density one for ordinary reduction over the connected monodromy field}},
  year = {2026},
  url = {https://zeng-jh.github.io/mathematical-papers-and-proofs/ordinary-reduction/},
  note = {AI-generated preprint}
}
```

## Reproduction

From the [build directory](build/), compile the TeX source with TeX Live.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

From the paper directory, run the finite calculations with Python 3.9 or later.

```sh
python -B certificates/check.py
```

Compare the output with [expected.txt](certificates/expected.txt). The separate [Lean replay instructions](formal/README.md) explain the pinned upstream libraries and the two formal targets.
