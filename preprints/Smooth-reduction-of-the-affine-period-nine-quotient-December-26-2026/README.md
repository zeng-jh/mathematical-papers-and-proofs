# [Smooth reduction of the affine period-nine quotient](paper.pdf)

**Author:** Jinhong Zeng

**Date:** December 26, 2026

**Disclosure:** AI-generated preprint.

**Lean verification:** Lean checked the algebraic smoothness theorem for the four specified fibers.

## Citation

```bibtex
@misc{Zeng:Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026,
  author = {Zeng, Jinhong},
  title = {{Smooth reduction of the affine period-nine quotient}},
  howpublished = {Mathematical Papers and Proofs preprint
                  \href{https://github.com/zeng-jh/mathematical-papers-and-proofs/blob/main/preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/paper.pdf}{Zeng:Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026}},
  year = {2026},
  note = {AI-generated preprint, version 1}
}
```

## Build

From [build](build/), run `latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex` with TeX Live. The output is `main.pdf`. The copy one level above is named `paper.pdf`.

[Markdown](paper.md) · [LaTeX](build/main.tex) · [Question](Problem.md) · [Verification scope](REVIEW.md) · [Lean](formal/README.md) · [Certificates](certificates/README.md) · [Checksums](SHA256SUMS.txt)

[Manuscript map](../../CONTENTS.md) · [Metadata](result.json)

## Result

Let $f_c(x)=x^2+c$, let $x_i=f_c^{\circ i}(x)$ and put

$$
R=\mathbf Z[c,x]/\bigl((x_9-x)/(x_3-x)\bigr).
$$

The generator of $C_9$ acts by substitution $x\mapsto x^2+c$ with $c$ fixed.

> **Theorem 1.1 (Affine reduction).** For every $p\in\{3,7,19,73\}$, the scheme
> $\operatorname{Spec}(\mathbf F_p\otimes_{\mathbf Z}R^{C_9})$ is smooth over $\mathbf F_p$.

This gives an affirmative answer to [Doyle et al., Question 10.2(1)](https://arxiv.org/pdf/1703.04172v2#page=33) with the integral affine model and reduction convention following Theorem 10.1. Invariants are taken before base change. Neither smoothness of the marked curve nor good reduction of a compactification is claimed.

## How to read the proof

The integral step uses the full period equations for three and nine iterates. Four fixed relations leave an invariant basis of rank $56$. For each prime, two functions on this algebra give plane equations. The Jacobian calculation in Lemma 3.1 also detects where these functions generate the algebra. An expansion at infinity proves that the equations are the actual characteristic polynomials. Two coprime polynomials then cover the entire parameter line.

- [Formal verification](formal/README.md) includes the statement, proof, pinned dependencies and the correspondence with the numbered results.
- [Arithmetic replay](certificates/README.md) reconstructs the polynomial tests using standard Python. The extra chart at $p=7$ is for a local calculation.
- [Metadata](result.json) and [file digests](SHA256SUMS.txt) identify this proposal. The [verification record](REVIEW.md) describes the scope of the checks.
