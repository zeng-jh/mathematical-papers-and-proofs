# Lean verification of ordinary reduction

[Theorem 1.1](../paper.pdf) · [Formal statement](Statement.lean#L288) · [Proof](Proof.lean#L13145) · [Recorded replay](Verification.txt) · [Original receipt](Receipt.json)

The checked theorem quantifies over number fields and positive-dimensional abelian varieties. It gives **one fixed finite extension** before taking the limit. The exception count includes every finite place where there is no good ordinary reduction. The denominator for relative natural density counts all finite places of the extension with norm at most the cutoff.

## Reading the declarations

| Formal object | Interpretation |
| --- | --- |
| [Abelian](Statement.lean#L166) | A smooth proper commutative group scheme with geometrically connected fibres of the stated relative dimension |
| [OrdinaryAt and ExtendsOver](Statement.lean#L178) | An abelian model over the local ring with compatible generic fibre and exactly $p^g$ geometric points killed by $p$ on the special fibre |
| [TateCoordinates](Statement.lean#L238) | Compatible bases for all levels of geometric 101-power torsion, with the actual Galois action |
| [IsConnectedField](Statement.lean#L268) | The embedded field's pointwise stabilizer equals the preimage of the geometric identity component in the Zariski closure |
| [ConnectedOrdinaryReduction](Statement.lean#L288) | This field has a negligible exceptional count and both densities equal to one |
| [PotentialDensityOne](Statement.lean#L203) | The two density conclusions over some fixed finite extension |

The final theorems are [connectedOrdinaryReduction](Proof.lean#L13145) and [potentialOrdinaryReduction](Proof.lean#L13148) in the namespace `OrdinaryGeometry`. Both have closed propositions. The [claim list](Claims.json) and [original verification receipt](Receipt.json) record their names. Both use only `propext`, `Classical.choice` and `Quot.sound`.

The Tate coordinates include the action on geometric points at every level. The entries of both a matrix and its inverse are used in forming the closure. [Field independence](Proof.lean#L13084) concerns changes of basis at the fixed prime 101. [The logarithmic normalization](Proof.lean#L12878) gives an equivalent definition of Dirichlet density. See [the review](../REVIEW.md) for what lies outside the check.

## Reproduce the check

Use Python 3.9 or later, Git, and Lean 4.34.1 with Lake. The pinned source is [constantterm/gln at 2e2c0bf](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474). Its manifest fixes Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The paper's [toolchain](lean-toolchain), [Lake configuration](lakefile.toml) and [manifest](lake-manifest.json) preserve the original project inputs. The workspace name in those files is retained for byte identity.

For a fresh build, start in this directory. The following commands use an empty directory named `G` and leave the upstream revision pinned. The checkout and build are large. Use a short path on Windows and enable long paths in the checkout if needed.

```sh
git init G
git -C G remote add origin https://github.com/constantterm/gln.git
git -C G fetch --depth 1 origin 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474
git -C G -c core.autocrlf=false -c core.longpaths=true checkout --detach FETCH_HEAD
(cd G && lake exe cache get)
python -B replay.py --build
```

With a prepared checkout and compiled dependencies, run the shorter command below. Supply the root of GLN, including its `.lake` directory. No other Lean project or compiled application module is needed.

```sh
python -B replay.py --gln /path/to/gln
```

The [replay script](replay.py) validates the [upstream file inventory](selection.json), package revisions and Lean compiler. The inventory includes auxiliary files consulted during development. The optional build requests the object files of the 43 direct GLN imports and their dependencies. It uses a temporary Lake configuration with one worker and a 20,000 MB Lean memory limit. A 13,000 MB limit was insufficient for one geometric module.

The script runs Lake in the pinned dependency workspace. It passes the exact statement followed by the proof to Lean in one module, appends two type checks and prints the transitive axiom dependencies. Compare both SHA-256 values and both PASS lines with [Verification.txt](Verification.txt). The replay does not issue or modify the original receipt. As usual the compiler, the local environment and the imported libraries are part of the trust boundary.
