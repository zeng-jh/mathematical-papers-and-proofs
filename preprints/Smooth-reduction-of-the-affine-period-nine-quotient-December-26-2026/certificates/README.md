# Arithmetic certificates

From this result’s root folder run `python -B certificates/check.py` with Python 3.9 or later. This optional replay reads the [nine charts](charts/) and uses only the standard library. The final message should be `Verified 9 charts, 4 covers and 6 local tests.` A failed check exits with an error. The [Lean proof](../formal/Proof.lean) contains its own witnesses and requires none of these files.

## Reading a chart

The filename `p7_k1_g1.json`, for example, describes the generator $L_{1,1}$ in characteristic $7$. In general the generator is

$$
L_{k,g}=\sum_{i=0}^8 x_i + k\sum_{i=0}^8 x_i x_{i+g},
\qquad i\in\mathbf Z/9\mathbf Z.
$$

All coefficients are least nonnegative residues modulo $p$. For `Q`, `A`, `B` and `C`, entry `[i][j]` multiplies $T^i c^j$. The empty row is zero and omitted high coefficients are zero. The array `E` is in ascending powers of $c$. The identity checked in $\mathbf F_p[c,T]$ is

$$
A Q + B\,\partial_T Q + C\,\partial_c Q = E(c).
$$

Six charts also have a `jet` object. Its arrays `g` and `h` are in ascending powers of $T$, padded to length $57$. They give the constant and linear terms of $Q(T,c)$ in powers of $c-a$. The checker compares both arrays, tests $E(a)\ne0$ against the six recorded values and computes $\gcd(g,g',h)$.

## Replaying the arithmetic

1. Enumerate the $56$ rotation classes of sign words of exact period nine. For each representative, solve $y_i^2=1+t y_{i+1}$ from the prescribed signs through degree $112$. Recheck all nine equations by multiplication.
2. Form $r=t\sum_i y_i+k\sum_i y_i y_{i+g}$ for each cycle. Verify that the $56$ prefixes modulo $t^{11}$ differ, then compare the product $\prod(T-r)$ modulo $t^{113}$ with $t^{112}Q(T/t^2,-t^{-2})$. The reported maximum order is the largest $t$-adic order of a pairwise difference of scaled roots.
3. Check the displayed Jacobian identity and compute the monic gcd of the two indicated polynomials $E$ for each prime. The target gcd is $1$. This gives a direct check of coverage. The Lean proof uses explicit Bézout coefficients that also include auxiliary factors.

| $p$ | First chart | Second chart | Extra local chart |
|---|---|---|---|
| $3$ | [$(2,2)$](charts/p3_k2_g2.json) | [$(0,1)$](charts/p3_k0_g1.json) | |
| $7$ | [$(0,1)$](charts/p7_k0_g1.json) | [$(2,1)$](charts/p7_k2_g1.json) | [$(1,1)$](charts/p7_k1_g1.json) |
| $19$ | [$(1,1)$](charts/p19_k1_g1.json) | [$(2,1)$](charts/p19_k2_g1.json) | |
| $73$ | [$(0,1)$](charts/p73_k0_g1.json) | [$(1,1)$](charts/p73_k1_g1.json) | |

The [checker](check.py) multiplies coefficient arrays by evaluating them at $2^{32}$ with explicit bounds against carries. Truncation to $113$ base digits implements reduction modulo $t^{113}$ before the entries are reduced modulo $p$. The replay covers the finite arithmetic only. Identification with the characteristic polynomials, the integral invariant basis and the geometric conclusion are justified in the [paper](../paper.pdf) and the formal proof.
