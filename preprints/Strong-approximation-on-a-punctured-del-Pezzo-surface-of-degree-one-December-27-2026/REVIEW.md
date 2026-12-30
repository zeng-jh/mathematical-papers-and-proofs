# Review record

[Version 1](README.md) · [Question](Problem.md) · [Manuscript](paper.pdf) · [Checksums](SHA256SUMS.txt)

## Evidence as of 27 December 2026

| Scope | Evidence and status |
|---|---|
| Original question | [Problem.md](Problem.md) reproduces the mathematical question with a descriptive heading. This particular question specializes [Wittenberg, Question 2.11](https://arxiv.org/pdf/1604.08543v3#page=14). |
| Formal proposition | [Research.Target](formal/Statement.lean#L153) and [Research.main_result](formal/Proof.lean#L25615) passed the [project check](formal/Receipt.json). The Workbench reported a matching statement review. |
| Archived copy | The [fresh replay](formal/Verification.txt) compiled the copied sources against the pinned Lake environment. Three type checks and five axiom queries passed. [Instructions](formal/README.md) are included. |
| Mathematical interpretation | [Section 7](paper.pdf) and the [translation note](formal/Model.md) give the passage from the intrinsic hypotheses to the Lean inputs and back to the adelic conclusion. These identifications are outside the Lean theorem. |
| Prose | Separate AI readers checked the draft against the question and formal statement and compared the arithmetic and quartic arguments with the proof. They reported no substantive discrepancy. Human mathematical review is pending. |
| Filing | The [Markdown text](paper.md) is available for human review. The PDF is built from the corresponding [TeX](build/main.tex). |

## Review boundary

The proof and paper were generated with Codex. The manuscript readers had prior exposure to parts of the argument. They checked the version 1 draft before the final clarifications and source table. Their comments led to explicit statements of the rational mark in Lemma 3.1, the content of a series with bounded denominators in Lemma 2.1, dominance in Lemma 5.1, and the return denominator in Lemma 5.2. The earlier project audit of a different double-cover argument does not constitute a review of the quartic construction in this paper.

The frozen Lean source begins with a historical comment about an incomplete route. The last declarations supply the remaining proof via a different construction. See the [proof guide](formal/Verification.md) for the correspondence. The receipt and replay describe the named coordinate theorem only.

## Next checks for a reader

1. Compare the intrinsic problem with the short sextic, chart and restricted product definitions in [Statement.lean](formal/Statement.lean). Check the direction of each transfer in §7.
2. Check the independence of the finite set in Lemma 2.1 and the forward reduction argument in Proposition 3.2. In §§5–6 test both evaluations of the involution, including the cubic degeneration.
3. Recompile from a clean environment and assess prior literature, attribution, authorship, disclosure and distribution rights before any external submission.

This preprint is open for review. Human approval and priority remain undetermined.

## Public edition

The public edition adopted section-based numbering and a named byline with AI disclosure on 30 December 2026. The mathematical statements, Lean sources and original verification reports are unchanged. The earlier review applies to the source version described above.
