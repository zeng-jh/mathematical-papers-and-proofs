# Review record

[Version 1](README.md) · [Problem](Problem.md) · [Paper](paper.pdf) · [Checksums](SHA256SUMS.txt)

## Evidence as of 26 December 2026

| Question | Evidence | Status |
|---|---|---|
| What was asked? | [Original question](Problem.md) and [Doyle et al., Definitions 3.3, 3.7 and Question 10.2(1)](https://arxiv.org/abs/1703.04172v2) | The paper uses the affine reduction convention after Theorem 10.1. |
| What did Lean check? | [Statement](formal/Statement.lean), [project receipt](formal/Receipt.json) and [fresh replay of this copy](formal/Verification.txt) | The model and all four algebraic smoothness assertions passed. |
| Can the numerical work be repeated? | [Arithmetic checker](certificates/check.py) and [chart data](certificates/charts/) | Nine chart tests, four covers and six specializations passed. |
| Was the manuscript examined? | A separate AI reviewer read the source manuscript against the proof and replayed the arithmetic. | The text clarifies fixed classes in the quotient and introduces the plane algebra before using it. No human sign-off is recorded. |

## Scope of review

The proof and text were produced with Codex. The original project also contains reviews of an earlier manuscript using another argument. Those reviews are not evidence of reader approval for this version. Any revised proof or statement requires a fresh check.

## Before external submission

1. Have a mathematician compare the precise model with the source question, especially the order of invariants and reduction at $3$.
2. Review the proof of Lemma 3.1, the precision argument of Lemma 4.1 and the proof-to-text correspondence. Recompile from a clean checkout using the pinned environment.
3. Check for prior solutions and agree on attribution, human authorship, disclosure and distribution rights. No claim of priority is made.

## Public edition

The public edition adopted section-based numbering and a named byline with AI disclosure on 30 December 2026. The mathematical statements, Lean sources and original verification reports are unchanged. The earlier review applies to the source version described above.
