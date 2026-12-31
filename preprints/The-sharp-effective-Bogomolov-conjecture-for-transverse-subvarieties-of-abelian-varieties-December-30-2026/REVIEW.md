# Review record

[Paper](paper.pdf) · [Question](Problem.md) · [Source](build/main.tex) · [Checksums](SHA256SUMS.txt)

## December 31, 2026

**Four coordinate statements checked in Lean 4.37.1.** The [proof](formal/Proof.lean#L85227) establishes the explicit bound in Theorem 1.1 and derives the fixed-polarization bound and both curve results. The [replay guide](formal/README.md) maps each result to its Lean declaration. The [original receipt](formal/Receipt.json) and [replay output](formal/Verification.txt) report only `propext`, `Classical.choice` and `Quot.sound`.

The formal proof reaches the bounds through a conormal energy estimate. The arithmetic Hodge argument in the article and the proof of optimality in Proposition 1.3 require separate review. The [model note](formal/Model.md) lists the steps needed to pass from abstract polarized abelian varieties to the projective coordinates, degrees and heights used in Lean.

## December 30, 2026

Jinhong Zeng is the named author. Codex generated the proposed argument and manuscript. Separate AI reviews examined the underlying argument before this public typesetting. These checks establish neither priority nor formal correctness.

The original edition preceded the Lean check. Corollaries 1.2, 7.1 and 7.2 depend on Theorem 1.1.

[Section 1](build/sections/00_intro.tex) includes the fixed-polarization deduction and a multiplication-map proof of optimality. The earlier checks concerned the argument underlying [the earlier manuscript](https://github.com/zeng-jh/mathematical-papers-and-proofs/blob/3e2c00f68c057230c4bc9caf3aa2fc9b8ddf5785/preprints/A-log-free-bound-for-the-essential-minimum-on-abelian-varieties-December-30-2026/paper.pdf).

## Questions for a reader

1. **Rationality and embeddings.** In [Section 2](build/sections/01_average_tangent.tex), check that the average tangent endomorphism is represented by one rational class at every embedding and that the inverse class is ample.
2. **Singular loci.** In [Section 3](build/sections/02_conormal_slopes.tex), check extension of the principal symbol across the exceptional locus, semistability on a single curve and all factors in the simplex integral.
3. **Small eigenvalues.** In [Section 4](build/sections/03_polarization.tex), check passage to the end of a slope block and the dimension argument giving the trace lower bound.
4. **Archimedean normalization.** In [Section 5](build/sections/04_covariance.tex), check the dual Grassmannian chart, the Fubini–Study factor and the two contributions to the energy.
5. **Arithmetic intersections.** In [Section 6](build/sections/05_hodge_index.tex), check integrability, geometric primitivity, the average of the two same-sign squares and the field-degree normalization in the fundamental inequality.
6. **Constants.** Check [Section 7](build/sections/06_curves.tex) with unnormalized geometric intersection degrees and the product polarization of degree two on the elliptic square.

Please identify the exact statement, section and equation when reporting a possible error.
