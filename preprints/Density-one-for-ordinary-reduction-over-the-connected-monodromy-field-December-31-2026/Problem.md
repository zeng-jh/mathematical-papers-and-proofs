# The potential density-one ordinary reduction conjecture

Let $K$ be a number field and let $A/K$ be an abelian variety of dimension $g>0$. At a finite place $v$ of good reduction, let $p$ be its residue characteristic and $A_v$ the special fibre. The reduction is ordinary when

$$
\#A_v[p]\,(\overline{\mathbf F}_p)=p^g .
$$

Write $Nv$ for the cardinality of the residue field and $\pi_L(x)$ for the number of finite places of a number field $L$ of norm at most $x$.

## Natural density

Does there exist a single finite extension $L/K$, depending only on $A$ and $K$, such that

$$
\lim_{x\to\infty}
\frac{\#\{v\text{ finite in }L:Nv\le x,\ A_L\text{ has good ordinary reduction at }v\}}
     {\pi_L(x)}=1 \, ?
$$

The denominator includes places of all residue degrees. The prime ideal theorem makes this equivalent to an exceptional count of $o(x/\log x)$ as $x$ tends to infinity through all real values.

## The connected monodromy field

Fix a rational prime $\ell$. Let $G$ be the Zariski closure of the image of the absolute Galois group of $K$ on the rational Tate module $V_\ell A$. Write $K^{\mathrm{conn}}$ for the fixed field of the inverse image of $G^\circ$. Can one always take $L=K^{\mathrm{conn}}$?

## Dirichlet density

For this same field, does the quotient

$$
\frac{\sum_{v\text{ good ordinary}}(Nv)^{-s}}
     {\sum_{v\text{ finite}}(Nv)^{-s}}
$$

tend to one as $s\downarrow1$? See [Pink, §7](https://people.math.ethz.ch/~pink/ftp/AMT-v3.pdf). The [natural-density formulation](https://arxiv.org/abs/2508.11174) implies this limit by partial summation.

## A test over the rational numbers

For the Jacobian of the smooth projective curve with equation $y^2=x^7-x-1$, do the good ordinary rational primes have natural density one over $\mathbf Q$ itself?

[Theorem 1.1](paper.pdf) answers the general questions at the fixed auxiliary prime 101. [The Lean proof](formal/README.md) covers both densities and the field condition. The septic example in Corollary 1.2 is a separate application. See the [verification record](REVIEW.md).
