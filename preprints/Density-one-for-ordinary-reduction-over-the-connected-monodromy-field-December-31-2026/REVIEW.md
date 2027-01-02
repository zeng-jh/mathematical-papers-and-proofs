# Verification record

**January 1, 2027 · AI-generated preprint · Theorem 1.1 checked in Lean 4.34.1**

[Manuscript](paper.pdf) · [Lean sources and replay](formal/README.md) · [Verification output](formal/Verification.txt) · [Original receipt](formal/Receipt.json)

## Scope of the result

For every positive-dimensional abelian variety over a number field, the [first declaration](formal/Proof.lean#L13145) gives a finite extension characterized by the connected component of the geometric 101-adic monodromy group. The number of finite places of that field of norm at most $x$ failing good ordinary reduction is $o(x/\log x)$. The same set of good ordinary places has relative natural and Dirichlet density one. The [second declaration](formal/Proof.lean#L13148) gives the existence statement with no field specification.

The [source statements](formal/Statement.lean) encode the abelian variety as a group scheme, ordinarity by geometric $p$-torsion on a good model, and monodromy by compatible coordinates on torsion at all levels. The [formal guide](formal/README.md) gives the exact definitions and hypotheses. Each theorem depends only on propositional extensionality, classical choice and the quotient axiom. An additional audit of the 750 named theorems in the application returned the same axiom bounds in the modular and combined builds.

## Comparing the arguments

The paper and Lean give separate derivations of the same general result. [Appendix B](build/sections/09_formal.tex) explains the choices that differ. A reader checking the text can focus on the following steps.

1. [Descent](build/sections/02_descent.tex) uses finitely many powers at a common window width. It rules out a positive upper density of exceptions along any subsequence.
2. [The concentration argument](build/sections/05_concentration.tex) uses two Bessel inequalities on different domains. Moving test labels may be chosen at a fixed point. The marking transported between intervals stays fixed. The formal proof builds a frame for one exterior degree at a time.
3. [The exchange](build/sections/06_transfer.tex) uses uniformity in the order to send the extra term to zero. The integral of the translated error is bounded by the mass of the smaller-prime labels times the original band integral. [The formal thin estimate](formal/Proof.lean#L12149) first sums over a full prime window. Only then is the measure restricted to the moving subset.
4. [The geometric inputs](formal/Proof.lean#L8970) and [analytic construction](formal/Proof.lean#L13117) are instantiated in the proof. [Appendix A](build/sections/08_sources.tex) and the [source inventory](SOURCES.md) identify upstream results. Sutherland's [verification of GLN](https://math.mit.edu/~drew/gln/) has its own comparison targets. The application has a separate local check.

## Boundaries of verification

- The check fixes the auxiliary prime at 101. It proves independence of the choice of compatible coordinates at this prime. Independence across auxiliary primes is cited separately in the paper.
- [Corollary 1.2](build/sections/07_fields.tex) also uses the Galois group of the septic and Zarhin's monodromy theorem. The Lean declarations do not cover this specialization. The [finite checker](certificates/check.py) reproduces the discriminant, the factorization tests and the local example at 23. Its [expected output](certificates/expected.txt) includes the twisted traces $-2$ and $-1094/23$. These calculations supply no density estimate.
- Five AI reviewers examined the earlier proposed argument. A separate AI reviewer compared the formal definitions with the intended general theorem. Later editorial work included reviewers who had seen the proof. Neither human peer review nor a priority determination is claimed.

The [manifest](SHA256SUMS.txt) covers the distributed files except itself. The repository catalogue checker tests file integrity. To repeat the proof check, use the [Lean replay](formal/README.md).
