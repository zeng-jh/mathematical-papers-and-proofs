# The coordinate model

[Problem](../Problem.md) · [Lean definitions](Statement.lean) · [Paper, §4](../paper.pdf) · [Paper, §7](../paper.pdf)

For the implication in the paper we need the following direction. Every instance of the geometric question supplies the hypotheses of `Research.Target`, and its conclusion gives the desired density. These identifications are mathematical arguments outside the compiled proposition.

| Geometric data | Coordinate data and reason |
|---|---|
| $X$ and its rational, geometric and local points | [Equation and cone](Statement.lean#L33). The anticanonical ring yields the short sextic in weights $1,1,2,3$ over the number field. Normalize $x$, $y$ or $w/z$ to one on the three charts. This realizes every point by a representative and identifies the punctured cone locally with a product with the multiplicative group. |
| Projective embedding | [Seven cubic coordinates](Statement.lean#L51). Reducing $z^3$ shows generation of the third Veronese ring. Nonproportionality of the projective vectors detects distinct points. |
| A conic fibration | [Charts](Statement.lean#L97) and [geometric fibre test](Statement.lean#L112). Twist the dual of the defining line bundle by a sufficiently high hyperplane power, take finitely many generating sections, and multiply by the two sections defining the morphism. The resulting pairs agree where defined. By adjunction a smooth geometric conic fibre has embedding degree six, and the general such fibres give the required parametrizations. |
| Positive intersection | [Every pair of labels occurs](Statement.lean#L125). Otherwise there are disjoint representatives of the two geometric fibre classes. |
| Off-$S$ topology | [Representatives](Statement.lean#L83) carry the pullback of the projective topology. All archimedean places are excluded, so [the index type](Statement.lean#L131) omits only the remaining finite part of $S$. Properness gives the full product for $X$. |
| Deletion and integrality | [Apart and Separate](Statement.lean#L68) use minors. After primitive normalization the latter is the existence of a unit minor, exactly distinct projective reductions. The projective closure minus the marked section gives these local integral sets. |
| Strong approximation | [StrongOff](Statement.lean#L147) uses the cofinite restricted product, with almost-everywhere membership of each punctured rational point. The open sets and integral conditions are saturated under changing representatives, so the surjections on points transport density in the required directions. |

The statement [at line 153](Statement.lean#L153) retains both fibrations even though the moving construction can use the first. The proof does not assume either fibre is smooth at the puncture. See the [review record](../REVIEW.md) for what has been checked.
