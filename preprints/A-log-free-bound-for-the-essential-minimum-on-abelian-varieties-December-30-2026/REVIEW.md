# Review record

[Paper](paper.pdf) · [Question](Problem.md) · [Source](build/main.tex) · [Checksums](SHA256SUMS.txt)

## Version 2 · December 30, 2026

Jinhong Zeng is the named author. Codex generated the proposed argument and manuscript. Separate AI reviews examined the underlying argument before this public typesetting. These checks establish neither priority nor formal correctness.

**Formal status.** Lean verification is in progress. This edition contains no certified theorem for the main bound, the abelian surface specialization or the elliptic square specialization. Corollaries 1.2, 7.1 and 7.2 depend on Theorem 1.1.

Version 2 adds the fixed-polarization deduction and a multiplication-map proof of optimality in [Section 1](build/sections/00_intro.tex). The earlier checks concerned the argument underlying [version 1](https://github.com/zeng-jh/mathematical-papers-and-proofs/blob/3e2c00f68c057230c4bc9caf3aa2fc9b8ddf5785/preprints/A-log-free-bound-for-the-essential-minimum-on-abelian-varieties-December-30-2026/paper.pdf).

## Questions for a reader

1. **Rationality and embeddings.** In [Section 2](build/sections/01_average_tangent.tex), check that the average tangent endomorphism is represented by one rational class at every embedding and that the inverse class is ample.
2. **Singular loci.** In [Section 3](build/sections/02_conormal_slopes.tex), check extension of the principal symbol across the exceptional locus, semistability on a single curve and all factors in the simplex integral.
3. **Small eigenvalues.** In [Section 4](build/sections/03_polarization.tex), check passage to the end of a slope block and the dimension argument giving the trace lower bound.
4. **Archimedean normalization.** In [Section 5](build/sections/04_covariance.tex), check the dual Grassmannian chart, the Fubini–Study factor and the two contributions to the energy.
5. **Arithmetic intersections.** In [Section 6](build/sections/05_hodge_index.tex), check integrability, geometric primitivity, the average of the two same-sign squares and the field-degree normalization in the fundamental inequality.
6. **Constants.** Check [Section 7](build/sections/06_curves.tex) with unnormalized geometric intersection degrees and the product polarization of degree two on the elliptic square.

Please identify the exact statement, section and equation when reporting a possible error.
