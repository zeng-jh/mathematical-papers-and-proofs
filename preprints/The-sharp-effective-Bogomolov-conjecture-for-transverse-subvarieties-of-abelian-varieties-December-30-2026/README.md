# [The sharp effective Bogomolov conjecture for transverse subvarieties of abelian varieties](paper.pdf)

**Author:** Jinhong Zeng

**Date:** December 30, 2026

**Disclosure:** AI-generated preprint.

**Lean verification.** Lean checks the coordinate formulations of Theorem 1.1 and Corollaries 1.2, 7.1 and 7.2. The [model note](formal/Model.md) explains the geometric interpretation outside Lean. Proposition 1.3 on optimality is separate.

[Statement](formal/Statement.lean#L120) · [Proof](formal/Proof.lean#L85227) · [Replay instructions](formal/README.md) · [Recorded output](formal/Verification.txt) · [Original receipt](formal/Receipt.json)

## Citation

```bibtex
@misc{Zeng:The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026,
  author = {Zeng, Jinhong},
  title = {{The sharp effective Bogomolov conjecture for transverse subvarieties of abelian varieties}},
  howpublished = {Mathematical Papers and Proofs preprint
                  \href{https://github.com/zeng-jh/mathematical-papers-and-proofs/blob/main/preprints/The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026/paper.pdf}{Zeng:The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026}},
  year = {2026},
  note = {AI-generated preprint}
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

[Publication history](../../history.md)
