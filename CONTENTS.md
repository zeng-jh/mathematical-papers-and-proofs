# Mathematics manuscript collection

**Three manuscripts covering three result families.**

[**Read the overview PDF**](overview.pdf).

## Manuscript map

Each title opens the PDF. Each preprint directory includes its citation and reproducible sources.

<table>
<thead><tr><th align="left">Arithmetic geometry</th></tr></thead>
<tbody><tr>
<td>

**The sharp effective Bogomolov question.** For a transverse subvariety of an abelian variety, the proposed proof gives a dimension-dependent constant and the exact inverse-codimension power of the ratio of ambient and subvariety degrees. It includes curves on abelian surfaces and elliptic squares.

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[A log-free bound for the essential minimum on abelian varieties](preprints/A-log-free-bound-for-the-essential-minimum-on-abelian-varieties-December-30-2026/paper.pdf)

Let $`V`$ be a transverse subvariety of positive dimension $`n`$ and codimension $`r`$ in a polarized abelian variety $`(A,L)`$ of dimension $`g`$. We propose a lower bound for its essential minimum with the exact power $`1/r`$ of the ratio $`\deg_L A/\deg_L V`$ and an explicit constant depending only on $`g`$ and $`n`$. The key estimate bounds a product of conormal slopes by a determinant of averaged tangent projections. It allows us to choose the rank of a conormal subbundle together with a new polarization. A covariance calculation on a square of a resolution then supplies a test function for the arithmetic Hodge index theorem. We give the resulting constants for curves on abelian surfaces and on the square of an elliptic curve. Full Lean verification of the proposed bound is in progress.

**Lean verification.** Proposed proof. Full Lean verification is in progress.

[Files and citation](preprints/A-log-free-bound-for-the-essential-minimum-on-abelian-varieties-December-30-2026/README.md) · [Question](preprints/A-log-free-bound-for-the-essential-minimum-on-abelian-varieties-December-30-2026/Problem.md) · [LaTeX](preprints/A-log-free-bound-for-the-essential-minimum-on-abelian-varieties-December-30-2026/build/main.tex) · [Markdown](preprints/A-log-free-bound-for-the-essential-minimum-on-abelian-varieties-December-30-2026/paper.md) · [Verification record](preprints/A-log-free-bound-for-the-essential-minimum-on-abelian-varieties-December-30-2026/REVIEW.md)

</td>
</tr></tbody>
</table>

<table>
<thead><tr><th align="left">Arithmetic geometry</th></tr></thead>
<tbody><tr>
<td>

**Strong approximation after removing a point.** For a degree-one del Pezzo surface with two suitable conic fibrations, the question is whether removing a rational point preserves strong approximation off the same places. A varying birational involution treats a point critical for both fibrations.

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Strong approximation on a punctured del Pezzo surface of degree one](preprints/Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026/paper.pdf)

Suppose a degree-one del Pezzo surface over a number field carries two conic fibrations with positive geometric intersection and satisfies strong approximation off a finite set containing the archimedean places. We show that deleting any rational point preserves strong approximation off the same set. The issue is to avoid the puncture modulo every untested prime, even when both fibrations are critical there. On a quartic model we construct a family of birational involutions whose images of the point have varying fibre label. We then use a rational conic through an approximating point to correct the remaining local collisions. A formal power series argument makes the exceptional primes independent of that conic. The accompanying Lean proof checks a coordinate formulation. We give the geometric and adelic identifications separately.

**Lean verification.** Coordinate theorem checked in Lean. The geometric and adelic identifications require separate review.

[Files and citation](preprints/Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026/README.md) · [Question](preprints/Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026/Problem.md) · [LaTeX](preprints/Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026/build/main.tex) · [Markdown](preprints/Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026/paper.md) · [Verification record](preprints/Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026/REVIEW.md) · [Lean replay](preprints/Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026/formal/README.md) · [Model](preprints/Strong-approximation-on-a-punctured-del-Pezzo-surface-of-degree-one-December-27-2026/formal/Model.md)

</td>
</tr></tbody>
</table>

<table>
<thead><tr><th align="left">Arithmetic dynamics</th></tr></thead>
<tbody><tr>
<td>

**Smooth reduction of a dynatomic quotient.** The integral affine quotient of the quadratic period-nine curve is studied at the four primes 3, 7, 19 and 73. The argument uses an integral invariant basis and two open charts for each prime.

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Smooth reduction of the affine period-nine quotient](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/paper.pdf)

For the family $`x\mapsto x^2+c`$, we prove that the affine quotient of the period-nine dynatomic curve over $`\mathbf Z`$ has smooth reduction at $`3,7,19`$ and $`73`$. We construct an integral basis of the invariant algebra and cover each reduction by two plane curves on suitable open sets. A single identity in the plane Jacobian ideal both certifies smoothness and forces the chosen coordinate to generate the algebra locally. Expansions at infinity identify the plane equations to finite precision. A Lean formalization verifies the algebraic theorem, including the polynomial identities.

**Lean verification.** Algebraic theorem checked in Lean. Nine chart certificates are available.

[Files and citation](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/README.md) · [Question](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/Problem.md) · [LaTeX](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/build/main.tex) · [Markdown](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/paper.md) · [Verification record](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/REVIEW.md) · [Lean replay](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/formal/README.md) · [Finite calculations](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/certificates/README.md)

</td>
</tr></tbody>
</table>

[Collection](README.md) · [History](history.md)
