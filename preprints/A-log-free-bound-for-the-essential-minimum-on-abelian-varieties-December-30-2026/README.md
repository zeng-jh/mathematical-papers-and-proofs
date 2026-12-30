# [The sharp effective Bogomolov conjecture for transverse subvarieties of abelian varieties](paper.pdf)

**Author:** Jinhong Zeng

**Date:** December 30, 2026 · Version 2

**Disclosure:** AI-generated preprint.

**Lean verification:** Full verification of the proposed proof and its corollaries is in progress.

## Citation

```bibtex
@misc{Zeng:Sharp-Effective-Bogomolov-2026-v2,
  author = {Zeng, Jinhong},
  title = {{The sharp effective Bogomolov conjecture for transverse subvarieties of abelian varieties}},
  howpublished = {Mathematical Papers and Proofs preprint
                  \href{https://github.com/zeng-jh/mathematical-papers-and-proofs/blob/main/preprints/A-log-free-bound-for-the-essential-minimum-on-abelian-varieties-December-30-2026/paper.pdf}{Zeng:Sharp-Effective-Bogomolov-2026-v2}},
  year = {2026},
  note = {AI-generated preprint, version 2}
}
```

## Build

From [build](build/), run `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex` with TeX Live. The output is `main.pdf`. The copy one level above is named `paper.pdf`.

[Markdown](paper.md) · [LaTeX](build/main.tex) · [Question](Problem.md) · [Verification scope](REVIEW.md) · [Checksums](SHA256SUMS.txt)

[Manuscript map](../../CONTENTS.md) · [Metadata](result.json)

## The sharp effective Bogomolov conjecture

The proposed proof covers transverse integral subvarieties $V$ of every positive dimension $n$ and codimension $r=g-n>0$ in a polarized abelian variety $(A,L)$ over a number field. Theorem 1.1 gives
$$
\mu_L(V)\ge c_{g,n}\left(\frac{\deg_L A}{\deg_L V}\right)^{1/r}.
$$

[Corollary 1.2](build/sections/00_intro.tex) recovers the conjectured degree bound with no logarithmic or exponent loss. Proposition 1.3 explains why the power $1/r$ is optimal. The coefficient $c_{g,n}$ depends only on the two dimensions.

The [curve corollaries](build/sections/06_curves.tex) give $\mu_L(C)\deg_L C\ge L^2/95\,551\,488$ for abelian surfaces and $1/47\,775\,744$ on elliptic squares with the product principal polarization.

## Version note

This revision of [the first edition](https://github.com/zeng-jh/mathematical-papers-and-proofs/blob/3e2c00f68c057230c4bc9caf3aa2fc9b8ddf5785/preprints/A-log-free-bound-for-the-essential-minimum-on-abelian-varieties-December-30-2026/paper.pdf) names the conjecture, explains its relation to earlier estimates, proves optimality of the exponent and adds an account of the AI contribution. The main inequality and its constants are unchanged.
