# Replaying the Lean proof

[Question](../Problem.md) · [Paper](../paper.pdf) · [Statement](Statement.lean#L153) · [Proof](Proof.lean#L25615) · [Replay output](Verification.txt)

The checked declaration is `Research.main_result : Research.Target`. [Statement.lean](Statement.lean) and [Proof.lean](Proof.lean) form **one Lean module**. The first file fixes the imports and proposition. The second continues the proof, with its final three declarations at [lines 25609–25616](Proof.lean#L25609). The sources are byte copies of the checked inputs. The opening comment of Proof.lean describes an earlier partial stage. The [verification guide](Verification.md) explains how the completed proof closes the target.

## Run locally

Use Python 3.9 or later and elan with Lake on the command path. Work from this directory. The first command prepares dependencies and the mathlib cache for a fresh checkout.

~~~sh
lake exe cache get
python -B verify.py
~~~

To reuse an existing prepared Lake workspace, run `python -B verify.py --workspace PATH`. The [archived replay](Verification.txt) used this option. The [wrapper](verify.py) compares the toolchain, Lake file and manifest, checks the compiler version, prints the source hashes and creates a temporary Lean module. It appends three type checks and five axiom queries. Any compiler failure, unexpected output or reported axiom outside `propext`, `Classical.choice` and `Quot.sound` fails the replay. The expected last line is

~~~text
PASS  Research.main_result : Research.Target
~~~

The pins are [Lean 4.37.1](lean-toolchain) and [mathlib 58f6e1ab](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Keep [lakefile.toml](lakefile.toml) and the [lockfile](lake-manifest.json) unchanged. The replay trusts the chosen toolchain and its compiled dependencies. Rebuild in a fresh checkout if those are in doubt.

## Scope of the evidence

[Claims.json](Claims.json) and [Receipt.json](Receipt.json) record the original project check. Its digest covers additional project inputs. The receipt alone cannot certify later edits or be installed as a new project run. The separate replay compiles the archived source directly. The [translation note](Model.md) locates the mathematical steps connecting the coordinate theorem to the question, and the [review record](../REVIEW.md) identifies checks still pending.
