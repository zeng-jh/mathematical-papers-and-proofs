# Replaying the sharp effective Bogomolov bounds

[Paper](../paper.pdf) · [Coordinate model](Model.md) · [Original receipt](Receipt.json) · [Replay output](Verification.txt)

Lean checks the following four propositions. Each theorem name links to its proof. The first two results cover every positive dimension and codimension allowed by the [model](Statement.lean#L63).

| Paper | Closed proposition | Lean theorem |
| --- | --- | --- |
| Theorem 1.1, explicit bound | [`Research.General`](Statement.lean#L120) | [`Research.general_gv2`](Proof.lean#L85227) |
| Corollary 1.2, fixed polarization | [`Research.Target`](Statement.lean#L125) | [`Research.main_result`](Proof.lean#L85230) |
| Corollary 7.1, abelian surfaces | [`Research.Surface`](Statement.lean#L130) | [`Research.surface_curve`](Proof.lean#L85233) |
| Corollary 7.2, elliptic squares | [`Research.EllipticSquare`](Statement.lean#L150) | [`Research.elliptic_square`](Proof.lean#L85236) |

## Run the verification

Use Python 3.9 or later and elan with Lake on the command path. In this directory, prepare the dependencies for a fresh checkout and run the [replay script](verify.py).

~~~sh
lake exe cache get
python -B verify.py
~~~

For an existing Lake workspace with the same pins, use `python -B verify.py --workspace PATH`. The [recorded run](Verification.txt) used this option. The pins are [Lean 4.37.1](lean-toolchain), the [Lake configuration](lakefile.toml) and the [dependency manifest](lake-manifest.json), including [Mathlib 58f6e1ab](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

[Statement.lean](Statement.lean) and [Proof.lean](Proof.lean) form a single module. The script concatenates the sources, appends the proposition and theorem type checks from [Claims.json](Claims.json) and requests the transitive axiom dependencies of each theorem. It checks the SHA-256 digest of that entire input against the original receipt before sending it to Lean on standard input.

A successful run ends with these four lines.

~~~text
PASS  Research.general_gv2 : Research.General
PASS  Research.main_result : Research.Target
PASS  Research.surface_curve : Research.Surface
PASS  Research.elliptic_square : Research.EllipticSquare
~~~

The script rejects unexpected diagnostics or axiom reports. Each target uses only `propext`, `Classical.choice` and `Quot.sound`. The replay relies on the selected Lean installation and its compiled dependencies. The original receipt also records a project digest covering additional review files. The portable check reproduces the Lean script and checks the four results directly.

## Reading the proof

The final implication applies [the reduction to conormal energy](Proof.lean#L76266) to [the proof of that estimate](Proof.lean#L85211). The [fixed-polarization deduction](Proof.lean#L541) takes the minimum over dimensions before quantifying over subvarieties. The [surface and square deductions](Proof.lean#L556) give the two explicit curve bounds.

The formal proof uses a different argument for the energy estimate from the arithmetic Hodge argument in the article. The [model note](Model.md) explains the geometric interpretation that remains outside Lean. Proposition 1.3 on optimality of the exponent is outside the four claims.
