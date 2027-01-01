# Mathematics manuscript collection

**Four manuscripts covering four result families.**

[**Read the overview PDF**](overview.pdf).

## Manuscript map

Each title opens the PDF. Each preprint directory includes its citation and reproducible sources.

<table>
<thead><tr><th align="left">Arithmetic geometry</th></tr></thead>
<tbody><tr>
<td>

**Ordinary reduction.** The exceptional places of an abelian variety over its connected monodromy field have counting function $o(x/\log x)$. The proof compares divisibility at two different scales.

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Density one for ordinary reduction over the connected monodromy field](preprints/Density-one-for-ordinary-reduction-over-the-connected-monodromy-field-December-31-2026/paper.pdf)

We prove that every positive-dimensional abelian variety over a number field has good ordinary reduction at a set of finite places of natural density one over its connected monodromy field. The same places have Dirichlet density one. The key step compares two short intervals in the logarithm of the residue characteristic. Divisibility of an exterior trace at a positive proportion of the larger primes forces integrality of a power trace at almost all of the smaller primes. We derive the comparison from estimates for averages of flags in the GaussianModel library. Connected monodromy allows us to vary the set of primes used for testing while keeping the marking fixed. A descent on the $p$-rank excludes every positive upper density of exceptions. The general theorem is formalized in Lean. We also give a separate argument over the rational numbers for the Jacobian of $y^2=x^7-x-1$.

**Lean verification.** Theorem 1.1 at 101, including the exceptional count and both densities, is verified. Corollary 1.2 and independence across auxiliary primes remain outside this check.

[Files and citation](preprints/Density-one-for-ordinary-reduction-over-the-connected-monodromy-field-December-31-2026/README.md) · [Question](preprints/Density-one-for-ordinary-reduction-over-the-connected-monodromy-field-December-31-2026/Problem.md) · [LaTeX](preprints/Density-one-for-ordinary-reduction-over-the-connected-monodromy-field-December-31-2026/build/main.tex) · [Markdown](preprints/Density-one-for-ordinary-reduction-over-the-connected-monodromy-field-December-31-2026/paper.md) · [Verification record](preprints/Density-one-for-ordinary-reduction-over-the-connected-monodromy-field-December-31-2026/REVIEW.md) · [Lean replay](preprints/Density-one-for-ordinary-reduction-over-the-connected-monodromy-field-December-31-2026/formal/README.md)

</td>
</tr></tbody>
</table>

<table>
<thead><tr><th align="left">Arithmetic geometry</th></tr></thead>
<tbody><tr>
<td>

**The sharp effective Bogomolov conjecture.** The proposed proof covers the degree formulation in all positive dimensions and codimensions. Corollary 1.2 gives the conjectured bound for a fixed polarization. Proposition 1.3 proves optimality of the exponent.

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[The sharp effective Bogomolov conjecture for transverse subvarieties of abelian varieties](preprints/The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026/paper.pdf)

We present a proof of the sharp effective Bogomolov conjecture in its degree formulation for transverse subvarieties of abelian varieties over number fields. Let $`V`$ have positive dimension $`n`$ and codimension $`r>0`$ in a polarized abelian variety $`(A,L)`$ of dimension $`g`$. We obtain $`\mu_L(V)\ge c_{g,n}(\deg_L A/\deg_L V)^{1/r}`$ with an explicit positive constant depending only on $`g`$ and $`n`$. The exponent is optimal and there is no logarithmic loss. The proof pairs the slopes of the conormal bundle with the eigenvalues of an average tangent projection. This determines a polarization and a test function for the arithmetic Hodge index theorem. We give explicit bounds for curves on abelian surfaces and on elliptic squares.

**Lean verification.** Lean checks the coordinate formulations of Theorem 1.1 and Corollaries 1.2, 7.1 and 7.2. The geometric interpretation and the optimality argument in Proposition 1.3 remain outside Lean.

[Files and citation](preprints/The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026/README.md) · [Question](preprints/The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026/Problem.md) · [LaTeX](preprints/The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026/build/main.tex) · [Markdown](preprints/The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026/paper.md) · [Verification record](preprints/The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026/REVIEW.md) · [Lean replay](preprints/The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026/formal/README.md) · [Model](preprints/The-sharp-effective-Bogomolov-conjecture-for-transverse-subvarieties-of-abelian-varieties-December-30-2026/formal/Model.md)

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

Let $`X`$ be a degree-one del Pezzo surface over a number field with two conic fibrations whose geometric fibre classes have positive intersection. If $`X`$ satisfies strong approximation off a finite set $`S`$ containing the archimedean places, then so does the complement of any rational point. This gives a case of Wittenberg's arithmetic purity question. When the deleted point is critical for both fibrations, we vary the centre of a birational involution to move the point to a smooth fibre. A uniform local estimate on conics then lets us avoid the deleted point modulo every remaining prime while preserving the original approximation conditions. Lean verifies a coordinate formulation. We give the geometric and adelic identifications separately.

**Lean verification.** Coordinate theorem checked in Lean. The geometric and adelic identifications are given separately in Section 7.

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

We prove that the integral affine quotient of the period-nine dynatomic curve for $`x\mapsto x^2+c`$ has smooth reduction at $`3,7,19`$ and $`73`$. This answers Question 10.2(1) of Doyle, Krieger, Obus, Pries, Rubinstein-Salzedo and West for this model. We construct a basis of the invariant algebra over $`\mathbf Z[c]`$ and cover each reduction by two plane charts. A single identity in the Jacobian ideal proves smoothness of a chart and shows that its coordinate generates the localized algebra. Expansions at infinity determine the characteristic equations. Lean verifies the algebraic theorem and the polynomial identities.

**Lean verification.** Algebraic theorem checked in Lean. Nine chart certificates are available.

[Files and citation](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/README.md) · [Question](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/Problem.md) · [LaTeX](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/build/main.tex) · [Markdown](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/paper.md) · [Verification record](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/REVIEW.md) · [Lean replay](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/formal/README.md) · [Finite calculations](preprints/Smooth-reduction-of-the-affine-period-nine-quotient-December-26-2026/certificates/README.md)

</td>
</tr></tbody>
</table>

[Collection](README.md) · [History](history.md)
