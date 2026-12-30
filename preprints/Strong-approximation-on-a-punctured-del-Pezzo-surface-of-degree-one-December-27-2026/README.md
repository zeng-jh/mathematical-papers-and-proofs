# [Strong approximation on a punctured del Pezzo surface of degree one](paper.pdf)

**Author:** Jinhong Zeng

**Date:** December 27, 2026

**Disclosure:** AI-generated preprint.

**Lean verification:** Lean checked the coordinate theorem. The geometric and adelic identifications in Section 7 remain outside that check.

## Citation

```bibtex
@misc{Zeng:Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026,
  author = {Zeng, Jinhong},
  title = {{Strong approximation on a punctured del Pezzo surface of degree one}},
  howpublished = {Mathematical Papers and Proofs preprint
                  \href{https://github.com/zeng-jh/mathematical-papers-and-proofs/blob/main/preprints/Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026/paper.pdf}{Zeng:Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026}},
  year = {2026},
  note = {AI-generated preprint, version 1}
}
```

## Build

From [build](build/), run `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex` with TeX Live. The output is `main.pdf`. The copy one level above is named `paper.pdf`.

[Markdown](paper.md) · [LaTeX](build/main.tex) · [Question](Problem.md) · [Verification scope](REVIEW.md) · [Lean](formal/README.md) · [Checksums](SHA256SUMS.txt)

[Manuscript map](../../CONTENTS.md) · [Metadata](result.json)

## Result

Let $k$ be a number field and let $S$ be a finite set of places containing all the archimedean places. Suppose $X$ is a smooth projective geometrically integral del Pezzo surface over $k$ with $K_X^2=1$. Assume it has two conic fibrations over $k$ with smooth conics as generic fibres and positive intersection of their geometric fibre classes.

> **Theorem 1.1.** If $X(k)$ is dense in $X(\mathbb A_k^S)$, then for every $P\in X(k)$ the rational points of $U=X\setminus\{P\}$ are dense in $U(\mathbb A_k^S)$.

The same set $S$ occurs on both sides. The topology on $U$ is the restricted product topology. Both fibrations may be critical at the puncture. This is the [punctured surface question](Problem.md), a special case of [Wittenberg’s Question 2.11](https://arxiv.org/pdf/1604.08543v3#page=14).

## Reading the argument

- [Sections 2–3](paper.pdf) explain how one conic through a rational point repairs all remaining local collisions. The finite set in Lemma 2.1 is independent of the chosen conic.
- [Sections 4–6](paper.pdf) produce a birational involution moving a critical point. The two residual intersections in Proposition 6.1 are tested on a geometric curve, so a second rational point of that curve is unnecessary.
- [Section 7](paper.pdf) explains the geometric and adelic identifications external to Lean. The [formalization guide](formal/README.md) includes replay instructions and a [paper-to-source map](formal/Verification.md).
- [Metadata](result.json), [checksums](SHA256SUMS.txt) and the [review record](REVIEW.md) identify this version.
