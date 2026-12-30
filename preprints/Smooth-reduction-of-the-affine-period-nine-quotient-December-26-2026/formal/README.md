# Check the formal result

[Paper](../paper.pdf) · [Question](../Problem.md) · [Frozen statement](Statement.lean) · [Proof body](Proof.lean) · [Replay output](Verification.txt)

The declaration is `D06.affine_smooth : D06.AffineSmooth`. The two files are **one Lean module**. The first fixes imports, objects and the proposition. The second contains the derivation and all mathematical witnesses. Its section headers refer to the author's working files. The assembled text is complete without those files or any Python arithmetic.

## Reproduce the check

Use Python 3.9 or later and elan with Lake on the command path. Work in this directory. With a fresh checkout, the first command downloads dependencies and the mathlib cache. Leave [the lockfile](lake-manifest.json) and [toolchain](lean-toolchain) unchanged.

~~~sh
lake exe cache get
python -B verify.py
~~~

An existing, prepared Lake workspace with matching pins can be reused with `python -B verify.py --workspace PATH`. This was the mode used for the [local replay](Verification.txt). The wrapper checks the toolchain version and compares the three pin files. It relies on the selected workspace's compiled dependencies. Use a fresh checkout if those are in doubt.

The [wrapper](verify.py) writes a temporary module from the exact statement and proof, appends the type check and eight axiom queries, and runs `lake env lean`. The expected last line is `PASS  D06.affine_smooth : D06.AffineSmooth`. A successful run uses only `propext`, `Classical.choice` and `Quot.sound` among the reported axioms. The version used here was Lean 4.37.1 with mathlib [58f6e1ab](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

## Paper to source

All names below are in `D06`. Line numbers refer to the version 1 assembly. Search by declaration name if a viewer cannot render the large file.

| Paper | Proof source |
|---|---|
| §1, Theorem 1.1 | [Model](Proof.lean#L43), [fixed ring](Proof.lean#L84), [ninth iterate](Proof.lean#L106), [affine_smooth](Proof.lean#L12180) |
| §2, Lemma 2.1 | [Equivariance](Proof.lean#L610), [invariant_lift](Proof.lean#L755) |
| §2, Proposition 2.2 | [invariantBasis](Proof.lean#L1024), [invariants_finrank](Proof.lean#L1037), [fiberPolyBasis_rank](Proof.lean#L1140) |
| §3, Lemma 3.1 | [Determinant calculation](Proof.lean#L3495), [Jacobi formula](Proof.lean#L3663), [functionals](Proof.lean#L3751), [JacobianAt.divides](Proof.lean#L5794) |
| §3, Proposition 3.2 and §5, gluing | [Local-to-global step](Proof.lean#L3282), [smoothAt_of_jacobians](Proof.lean#L5805) |
| §4, Lemma 4.1 | [Expansion.fiberP_of_certificates](Proof.lean#L11999), [Expansion.extraP_of_certificates](Proof.lean#L12022) |
| §5, Lemma 5.1 | `Packing.P{p}.Chart{i}.identification`, `.bezout`, `Packing.P{p}.cover`, [characteristic_identities](Proof.lean#L12173) |
| §6, supplementary tests | [six_local_checks](Proof.lean#L12149), [six_neighbourhoods](Proof.lean#L12163) |

The [project declaration](Claims.json) and [receipt](Receipt.json) record the original Workbench check, including the project-specific input digest. They do not replace verification on another system. The [arithmetic replay](../certificates/README.md) offers a separate way to inspect the computations. Its diagnostic maxima and degrees are outside the top-level proposition.
