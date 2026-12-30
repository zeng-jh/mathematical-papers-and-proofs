# Proof guide for version 1

The [formal target](Statement.lean#L153) is proved at the [end of the proof](Proof.lean#L25615). Both the [original receipt](Receipt.json) and the [fresh replay](Verification.txt) report only the standard axioms. The opening comment of the frozen proof records the status of an earlier reduction. The later argument passes through a moving involution and the conic family, avoiding the earlier requirement to supply a relative plane model.

## From the paper to the source

Line numbers refer to the separate files in this directory. All names are in the namespace `Research`. The table identifies parallel arguments and dependencies. Individual geometric lemmas in the paper need not have line-for-line Lean equivalents.

| Paper | Formal argument |
|---|---|
| Theorem 1.1 and §7 | [Representative and cone](Statement.lean#L38), [local separation](Statement.lean#L71), [charts and fibrations](Statement.lean#L97), [product and target](Statement.lean#L131), [main result](Proof.lean#L25615) |
| §2, integral tests | [Restricted product boxes](Proof.lean#L846), [reduction of forms](Proof.lean#L935), [primitive lifts](Proof.lean#L13438), [collision at the mark](Proof.lean#L13585) |
| Lemma 2.1 | [Sextic parametrization](Proof.lean#L11461), [normalizing a series ratio](Proof.lean#L12329), [implicit arc](Proof.lean#L12990), [sampling](Proof.lean#L13959), [return to the fibre](Proof.lean#L14171), [uniform escape](Proof.lean#L14527) |
| Lemma 3.1 | [A local root](Proof.lean#L2229) and [a local chart](Proof.lean#L2299) give an alternative to the analytic argument. [Density supplies the centre](Proof.lean#L1427). |
| Proposition 3.2 | [Reduction at the mark](Proof.lean#L11517), [transport of curves](Proof.lean#L11609), [curves through seeds](Proof.lean#L11846), [parameter approximation](Proof.lean#L1155), [strong approximation](Proof.lean#L1207) |
| Lemmas 4.1–4.2 | [Critical mark](Proof.lean#L16431), [cubic slices](Proof.lean#L19071), [interpolation](Proof.lean#L19183), [linear coefficient](Proof.lean#L19558), [reconstruction](Proof.lean#L19595), [descent](Proof.lean#L19790), [quartic model](Proof.lean#L20881) |
| Lemma 5.1 | [Stationarity](Proof.lean#L21401), [simple root](Proof.lean#L22168), [marked quartic](Proof.lean#L22717), [reverse identities](Proof.lean#L24119) |
| Lemma 5.2 | [Exchange of residual roots](Proof.lean#L22997), [pencil identity](Proof.lean#L23124), [preservation](Proof.lean#L23326), [involution](Proof.lean#L23363) |
| Proposition 6.1 | [First factorization](Proof.lean#L21577), [second factorization](Proof.lean#L21626), [variation](Proof.lean#L21805), [varying labels](Proof.lean#L22863), [test inputs](Proof.lean#L23792), [specialization](Proof.lean#L24964), [critical family](Proof.lean#L25599) |
| §§6–7, conclusion | [Second point from the exchange](Proof.lean#L17090), [choice of labels](Proof.lean#L17163), [critical move](Proof.lean#L5005), [assembly](Proof.lean#L14551), [final three declarations](Proof.lean#L25609) |

## Version identifiers

- Statement scope `737576dbbe64773e0ec0fc8dcf9304b73a51b4a9bc5305ac313d7702a0557f7b`
- Project check `f18b94c593666464ed7d6dfbf8d15c828c6b43044c97dc0ecb52452a0dd6fcd3`
- Manuscript body, SHA-256 `33b0eceed543439b383c240f9bfa0773601123e652d3e65d8279ceac59582cb8`

See the [replay guide](README.md) and [scope of review](../REVIEW.md).
