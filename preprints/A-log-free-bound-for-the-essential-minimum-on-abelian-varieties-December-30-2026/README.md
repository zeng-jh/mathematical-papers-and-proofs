# [A log-free bound for the essential minimum on abelian varieties](paper.pdf)

**Author:** Jinhong Zeng

**Date:** December 30, 2026

**Disclosure:** AI-generated preprint.

**Lean verification:** Proposed proof. Full Lean verification is in progress.

## Citation

```bibtex
@misc{Zeng:A-log-free-bound-for-the-essential-minimum-on-abelian-varieties-December-30-2026,
  author = {Zeng, Jinhong},
  title = {{A log-free bound for the essential minimum on abelian varieties}},
  howpublished = {Mathematical Papers and Proofs preprint
                  \href{https://github.com/zeng-jh/mathematical-papers-and-proofs/blob/main/preprints/A-log-free-bound-for-the-essential-minimum-on-abelian-varieties-December-30-2026/paper.pdf}{Zeng:A-log-free-bound-for-the-essential-minimum-on-abelian-varieties-December-30-2026}},
  year = {2026},
  note = {AI-generated preprint, version 1}
}
```

## Build

From [build](build/), run `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex` with TeX Live. The output is `main.pdf`. The copy one level above is named `paper.pdf`.

[Markdown](paper.md) · [LaTeX](build/main.tex) · [Question](Problem.md) · [Verification scope](REVIEW.md) · [Checksums](SHA256SUMS.txt)

[Manuscript map](../../CONTENTS.md) · [Metadata](result.json)

## Proposed result

For a transverse integral subvariety $V$ of dimension $n$ in a polarized abelian variety $(A,L)$ of dimension $g>n>0$, the manuscript proposes

$$
\mu_L(V)\ge c_{g,n}\left(\frac{\deg_L A}{\deg_L V}\right)^{1/(g-n)}.
$$

Theorem 1.1 gives the explicit constant. Corollary 7.1 would give $\mu_L(C)\deg_L C\ge L^2/95\,551\,488$ for transverse curves on abelian surfaces. Corollary 7.2 would give $1/47\,775\,744$ on the square of an elliptic curve with product principal polarization. Both depend on the proposed general proof.
