# Smooth reduction of the affine period-nine quotient

Jinhong Zeng<br>
AI-generated preprint<br>
December 26, 2026

**Abstract.** We prove that the integral affine quotient of the period-nine dynatomic curve for $x\mapsto x^2+c$ has smooth reduction at $3,7,19$ and $73$. This answers Question 10.2(1) of Doyle, Krieger, Obus, Pries, Rubinstein-Salzedo and West for this model. We construct a basis of the invariant algebra over $\mathbf Z[c]$ and cover each reduction by two plane charts. A single identity in the Jacobian ideal proves smoothness of a chart and shows that its coordinate generates the localized algebra. Expansions at infinity determine the characteristic equations. Lean verifies the algebraic theorem and the polynomial identities.

## 1. Introduction

An orbit of exact period nine for $f_c(x)=x^2+c$ has nine possible choices of a marked point. The quotient by iteration forgets the marking. For orbits of length nine we prove that this quotient has smooth reduction at every prime dividing $2^9-1$ or $2^9+1$. The case $p=3$ is of particular interest because the order of the group is then zero in the residue field.

Put $S=\mathbf{Z}[c]$, $x_0=x$ and $x_{i+1}=x_i^2+c$. In $S[x]$ write
$$
 F=x_3-x,\qquad G=x_9-x,\qquad H=G/F=\Phi_9(x,c).
$$
The substitution $\sigma(x)=x_1$, fixing $c$, induces an action of the cyclic
group of order nine on $R=S[x]/(H)$, as verified below. Put
$B=R^{\langle \sigma\rangle}$ and $Y_0(9)=\operatorname{Spec} B$.

> **Theorem 1.1 (Affine reduction).** For every $p\in\{3,7,19,73\}$, the scheme
> $$
> Y_0(9)\times_{\operatorname{Spec}\mathbf{Z}}\operatorname{Spec}\mathbf{F}_p=\operatorname{Spec} B_p,\qquad
>  B_p=\mathbf{F}_p\otimes_{\mathbf{Z}} B,
> $$
> is smooth over $\mathbf{F}_p$.

### Origins and consequences

Theorem 1.1 answers Question 10.2(1) of Doyle, Krieger, Obus, Pries, Rubinstein-Salzedo and West [1] for the integral affine quotient. We use their Definitions 3.3 and 3.7 and the reduction convention following their Theorem 10.1. The four primes arise from the factorizations
$$
 2^9-1=7\cdot73,\qquad 2^9+1=3^3\cdot19.
$$
At $c=0$ the map is squaring. At $c=-2$ it is induced by squaring under $z\mapsto z+z^{-1}$, since
$$
 (z+z^{-1})^2-2=z^2+z^{-2}.
$$
Thus $z^{2^9}=z$ and $z^{2^9}=z^{-1}$ account for the two exponents on the multiplicative group. The theorem covers the entire affine parameter line, including points where the projection to that line ramifies. It makes no assertion about a compactification.

### The method and its antecedents

Doyle and coauthors study the fibres at $0$ and $-2$ in their analysis of the discriminant. We work over the whole parameter ring. The first step is to take invariants over $\mathbf{Z}[c]$ and then reduce. At $3$ one cannot average over the group, so we construct an integral basis by lifting fixed classes.

A second difficulty is that a plane equation satisfied by a function $L$ on the quotient may identify distinct points. Write $P_L(c,T)$ for the characteristic polynomial of multiplication by $L$. We use a single identity
$$
 aP_L+b\,\partial_T P_L+h\,\partial_c P_L=E(c)
$$
to prove both that the plane curve is smooth over the prime field wherever $E(c)\ne0$ and that $L$ generates the entire algebra there. Two such identities with coprime right sides suffice at each prime.

### Proof overview

**1. Lift the invariants.** Section 2 compares the equations for the third and ninth iterates. Rotation of binary words describes the action in both rings. Four relations among the orbit sums leave a free module of rank $56$.

**2. Identify the plane charts.** Section 3 compares the powers of $L$ with the integral basis after reduction. The determinant of the change of generators divides $E^{56}$, so it is a unit wherever $E$ is a unit.

**3. Compute at infinity.** Section 4 substitutes $c=-t^{-2}$. The $(2^9-2^3)/9=56$ rotation classes of signs of exact period nine give evaluations of the quotient algebra. The degree bound in Lemma 4.1 makes the expansion through $t^{112}$ sufficient to recover the characteristic equation.

**4. Cover the parameter line.** Section 5 verifies two polynomial identities per prime and proves that the two opens cover. Section 6 explains the six specializations at $0$ and $-2$ and the scope of the Lean proof.

### Conventions

Indices on the $x_i$ are read modulo nine in $R$. For integers $k,g$ write
$$
 L_{k,g}=\sum_{i=0}^8 x_i + k\sum_{i=0}^8 x_i x_{i+g},
 \qquad L_0=L_{0,1}. \tag{1.1}
$$
We use the same symbols for these integral invariants and their images in $B_p$. We write $K=\mathbf{F}_p$ when the prime is fixed. Smoothness throughout is over $K$, so both partial derivatives of a plane equation enter the criterion.

## 2. The integral orbit basis

Set $A_n=S[x]/(x_n-x)$ for $n=3,9$. Substitution by $x_1$ acts on
$A_n$ with $\sigma^n=1$. To compare these modules put
$$
 U=\prod_{i=0}^2(x_i+x_{i+3}),\qquad V=\prod_{i=3}^5(x_i+x_{i+3}),
 \qquad J=(x_1+x_4)(x_2+x_5).
$$
Three successive differences of squares give $x_6-x_3=FU$ and
$x_9-x_6=FUV$. Thus $G=F(1+U+UV)$, so $H=1+U+UV$ is monic of degree
$504$ in $x$. Substitution in this expression gives
$$
 \sigma H=1+J(x_3+x_6)+JV(x_6+x_9),\qquad
 \sigma H-H=GJ(1+V).
$$
Consequently $\sigma$ descends to $R$ with $\sigma^9=1$, and there is
an equivariant exact sequence of $S$-modules
$$
0\longrightarrow A_3\xrightarrow{\ \cdot H\ } A_9
 \longrightarrow R\longrightarrow 0. \tag{2.1}
$$
Injectivity follows by cancelling $H$ in $S[x]$. The second identity
above is needed for equivariance of multiplication by $H$.

> **Lemma 2.1 (Lifting fixed classes).** The map $A_9^\sigma\longrightarrow B$ is surjective.

**Proof.** For $0\le b<2^n$ write $b=\sum_{i=0}^{n-1}b_i2^i$ with $b_i\in\{0,1\}$.
The product $m_b=\prod_i x_i^{b_i}$ is monic of degree $b$ in $x$.
By triangularity these products form an $S$-basis of $A_n$.
Substitution rotates the bits because $x_n=x$ in $A_n$.

Take a lift $u\in A_9$ of a fixed class in $R$. Write
$\sigma u-u=Hh$ with $h\in A_3$ using (2.1). Summing the
nine translates and using injectivity gives $\sum_{i=0}^8\sigma^i h=0$
in $A_3$. On a bit orbit of length $d=1$ or $3$, let $h_j$ be the
coefficients of $h$ in forward cyclic order. Each coefficient of the
sum is $(9/d)\sum_j h_j$. Since $S$ is torsion-free over $\mathbf{Z}$,
$\sum_j h_j=0$. Hence $k_j-k_{j-1}=h_j$ has a cyclic solution by
partial sums. Combining these solutions gives $k-\sigma k=h$.
Now $u+Hk$ is fixed and represents the required class. $\square$

> **Proposition 2.2 (Integral basis).** Label each orbit of nine-bit words by its greatest integer.
> For each label except $504,508,510,511$, take the sum of the $m_b$
> over the distinct words of that orbit. Their images form an $S$-basis
> of $B$ of rank $56$. They induce an $\mathbf{F}_p[c]$-basis of $B_p$.

**Proof.** The orbit sums are a basis of $A_n^\sigma$, since fixed coefficients
are constant on each orbit. For $n=9$ there are
$(512+2\cdot8+6\cdot2)/9=60$ orbits by counting fixed words of rotations.
For $n=3$ the labels are $0,4,6,7$. Multiplying these four sums by $H$
gives fixed classes in $A_9$ represented by monic polynomials of degrees $504,508,510,511$, all below $512$. These degrees are labels
since the unique representative of degree below $512$ of any nonzero
fixed class has degree equal to its largest orbit label.
Replace the four corresponding basis vectors by these products.
The change is unitriangular in order of degree. The products span the
fixed kernel in (2.1). Lemma 2.1 identifies the quotient with $B$. Tensoring this free module with $\mathbf{F}_p$ gives the last assertion. $\square$

## 3. A Jacobian identity gives a generator

Fix $p$ as in Theorem 1.1, put $K=\mathbf{F}_p$ and $D=K[c]$, and write $M_z$ for the matrix of multiplication by $z$ on $B_p$ in the basis
of Proposition 2.2. For $L\in B_p$ put
$$
 P=P_L=\det(TI-M_L),\qquad
 \delta_L=\det[\,1,L,\ldots,L^{55}\,]\in D,
$$
where the second matrix has coordinate columns in the same basis.
Set $A=D[T]/(P)$ and let $\tau$ be the class of $T$ in $A$.
An identity involving $P$ will let us work without computing $\delta_L$.

> **Lemma 3.1 (Power determinant).** If $E\in D$ and $a,b,h\in D[T]$ satisfy
> $$
> aP+bP_T+hP_c=E, \tag{3.1}
> $$
> then $\delta_L$ divides $E^{56}$ in $D$.

**Proof.** Reduce $\operatorname{adj}(TI-M_L)$ modulo $P$ to obtain a matrix $J_L$ over $A$.
The adjugate identity gives $J_L M_L=\tau J_L$.
Consider the $D$-linear functionals $\varphi:B_p\to A$ satisfying
$\varphi(Lz)=\tau\varphi(z)$. Their possible values at $1$ form
an ideal of $A$ since the functionals form an $A$-module.
For each $i,j$ the map
$$
 z\longmapsto (J_L M_z)_{ij}
$$
is such a functional, by $M_{Lz}=M_L M_z$. Its value at $1$ is
$(J_L)_{ij}$. Thus the ideal contains every entry of $J_L$.

Differentiate the determinant in $K[c,T]$ before passing to $A$.
Expansion by cofactors gives, in $A$,
$$
 \overline{P_T}=\operatorname{tr}(J_L),\qquad
 \overline{P_c}=-\operatorname{tr}(J_L\,\partial_c M_L).
$$
Both belong to the ideal, hence so does $E$ by (3.1).
Choose $\varphi$ with $\varphi(1)=E$. Then $\varphi(L^i)=E\tau^i$.
As $P$ is monic of degree $56$, the powers $1,\tau,\ldots,\tau^{55}$
form a $D$-basis of $A$. In these coordinates
$[\varphi][\,1,L,\ldots,L^{55}\,]=E I_{56}$.
Taking determinants proves the divisibility. $\square$

> **Proposition 3.2 (A smooth plane open).** Under the hypotheses of Lemma 3.1, the map
> $A[1/E]\to B_p[1/E]$ sending $\tau$ to $L$ is an isomorphism,
> and both algebras are smooth over $K$.

**Proof.** Cayley–Hamilton applied to $M_L$ and then to $1$ gives $P(L)=0$.
The matrix of the resulting homomorphism has determinant $\delta_L$,
which becomes a unit by Lemma 3.1.

For smoothness, let $I^2=0$ in a $K$-algebra $C$ and take a map
$A[1/E]\to C/I$. Lift $c,T$ arbitrarily to define
$\psi:K[c,T]\to C$. Then $\psi(P)\in I$. For
$\partial=b\partial_T+h\partial_c$, the element $\psi(\partial P)$
is a unit since it reduces to the image of $E$. Set
$\epsilon=\psi(P)/\psi(\partial P)$. The correction
$$
 q\longmapsto\psi(q)-\epsilon\,\psi(\partial q)
$$
is multiplicative because $\epsilon^2=0$. It kills $P$, keeps $E$
invertible and lifts the given map. This proves formal smoothness over $K$. Finite presentation gives smoothness. $\square$

The correction can move $c$. This is precisely why a nonzero $P_c$
can certify a smooth point even where $P_T$ vanishes.

## 4. Recognizing the characteristic equations at infinity

The input to Lemma 3.1 must be the characteristic polynomial
of multiplication in the actual invariant algebra. We identify it
by evaluating at $56$ cycles. Work in $K((t))$ with $c=-t^{-2}$.
Writing $x_i=y_i/t$ turns the iteration into
$$
y_i^2=1+t y_{i+1},\qquad i\in\mathbf{Z}/9\mathbf{Z} . \tag{4.1}
$$
For each word $s=(s_i)$ of nine signs there is a unique solution in
$K[[t]]$ with constant terms $s_i$. Indeed, if
$y_i=\sum_{n\ge0}u_{i,n}t^n$, $u_{i,0}=s_i$, one recovers each row by
$$
2s_i u_{i,n}=u_{i+1,n-1}-\sum_{j=1}^{n-1}u_{i,j}u_{i,n-j}
 \qquad(n\ge1). \tag{4.2}
$$
All four primes are odd, so the coefficient on the left is invertible.

Discard words fixed by rotation through three positions and choose one
representative of each remaining orbit. There are $(2^9-2^3)/9=56$
choices. These sign orbits index evaluations, whereas the bit orbits
of Proposition 2.2 index basis elements. For each chosen $s$
some $s_{i+3}\ne s_i$. Hence $x_{i+3}-x_i$ evaluates to a nonzero
Laurent series. Since $F$ divides this difference by iteration, $F$
is nonzero there. Equation (4.1) gives $G=0$, so $H=0$.
We therefore have a map $R\to K((t))$ for each chosen word. Restrict to $B$ and extend scalars to obtain $B_p\to K((t))$.

For $L=L_{k,g}$ let $r_s$ denote $t^2$ times its value. Thus
$$
r_s=t\sum_i y_i+k\sum_i y_i y_{i+g}. \tag{4.3}
$$
The value is unchanged by cyclic rotation.
> **Lemma 4.1 (Finite precision).** Suppose the $r_s$ are pairwise distinct modulo $t^{11}$.
> Let $Q=\sum_{i=0}^{56}Q_i(c)T^i$ be monic of degree $56$ in $T$
> with $\deg Q_i\le56-i$. If
> $$
> \prod_s(T-r_s)\equiv
>  \sum_{i=0}^{56}t^{2(56-i)}Q_i(-t^{-2})T^i
> \pmod{t^{113}} \tag{4.4}
> $$
> in $K[[t]][T]$, then $Q=P_L$.

**Proof.** Each $r_s/t^2$ is a root of $P_L(-t^{-2},T)$ by $P_L(L)=0$.
As the $56$ roots are distinct in $K((t))$ and the polynomial
is monic of degree $56$, the left side of (4.4) equals
$t^{112}P_L(-t^{-2},T/t^2)$ exactly. Write $P_i=[T^i]P_L$.
If $P_i-Q_i$ has degree $d\ge0$ then
$$
 \operatorname{ord}_t\!\left(t^{2(56-i)}(P_i-Q_i)(-t^{-2})\right)
 =2(56-i-d)\le112.
$$
The leading coefficient gives the unique lowest power of $t$.
This contradicts (4.4), which forces order at least $113$. $\square$

The bound in the lemma applies only to the proposed $Q$. No bound on
the unknown characteristic coefficients enters the test. In particular
the precision accounts for the constant coefficient in $T$, where
the power $t^{112}$ can still occur.

## 5. Polynomial certificates and the two-chart covers

For each of the following pairs of functions, the aim is to find polynomials $E_0,E_1$ as in (3.1) which have no common zero
even over an algebraic closure. Write
$m=\max_{s\ne s'}\operatorname{ord}_t(r_s-r_{s'})$ for a given function.
The numerical columns below are diagnostics from the arithmetic replay.

| $p$ | First chart | $m$ | $\deg E_0$ | Second chart | $m$ | $\deg E_1$ |
|---|---|---|---|---|---|---|
| $3$ | $L_{2,2}$ | 7 | 989 | $L_0$ | 10 | 252 |
| $7$ | $L_0$ | 10 | 428 | $L_{2,1}$ | 6 | 1084 |
| $19$ | $L_{1,1}$ | 6 | 1081 | $L_{2,1}$ | 6 | 1101 |
| $73$ | $L_0$ | 10 | 429 | $L_{1,1}$ | 6 | 1059 |

> **Lemma 5.1 (Eight charts).** For each row, both functions satisfy the separation and product tests
> of Lemma 4.1 for their respective candidate polynomials $Q$.
> For each such $Q$ there are polynomials $a,b,h$ with
> $aQ+bQ_T+hQ_c=E(c)$. The two $E$'s in each row generate $K[c]$ as an ideal.

**Proof by explicit certificates.** The directory `certificates/charts/` contains one file per chart.
For example, `p3_k2_g2.json` corresponds to $p=3$, $k=g=2$.
Use $k=0,g=1$ for $L_0$. An entry in row $i$, column $j$ is the
coefficient of $T^i c^j$, counted from zero. Missing coefficients are zero.

**Step 1.** Choose the least word in each orbit of length nine, ordered
lexicographically with $-1<1$. Apply (4.2) through degree $112$.
For each chart compute (4.3), retaining these same $113$
coefficients. The $56$ prefixes of length $11$ are distinct.

**Step 2.** Multiply the factors $T-r_s$ modulo $t^{113}$, starting with $1$.
At each step replace coefficient $v_i$ by $v_{i-1}-r_s v_i$, using
zero outside the previous range. For the final product $V$, form
$$
 q_{ij}=(-1)^j[t^{2(56-i-j)}T^i]V
 \qquad(0\le i\le56,\ 0\le j\le56-i).
$$
These entries agree with `Q`. The remaining coefficients through
$t^{112}$ vanish, giving (4.4). The row $i=56$ is $[1]$.

**Step 3.** Read $a,b,h$ from `A`, `B`, `C`. For each of the three
products use ordinary convolution in the two indices, differentiating
$Q$ entrywise first when required. Their sum has zero rows for $i>0$.
Row zero equals the array `E` in increasing powers of $c$.

**Step 4.** Euclidean division of the two $E$'s gives monic gcd $1$ in all
four rows. Equivalently, the Lean certificates exhibit
$W_0D_0E_0+W_1D_1E_1=1$ with $W_i,D_i\in K[c]$.
The $D_i$ are auxiliary factors. No identification with $\delta_L$ is used.

The file `certificates/check.py` performs these operations. The
Lean proofs of the polynomial identities use data internal to the proof. $\square$

### Proof of the main theorem

**Proof of Theorem 1.1.** Lemmas 4.1 and 5.1 identify both equations
in each row with the required characteristic polynomials.
By Proposition 3.2 the two opens where $E_0$ and $E_1$,
respectively, are invertible are smooth over $K$. Their union is $\operatorname{Spec} B_p$
by the unit ideal identity. Smoothness is local on the source. $\square$

## 6. Local checks and formal verification

### Six specializations

The two-chart cover also explains how to interpret checks at individual
parameters. For a chosen coordinate write, modulo $(c-a)^2$,
$$
 P_L(c,T)\equiv g_a(T)+(c-a)h_a(T),\qquad
 g_a=P_L(a,T),\quad h_a=(P_L)_c(a,T).
$$
Specializing (3.1) gives a linear combination of
$g_a,g_a',h_a$ equal to $E(a)$. If $E(a)\ne0$, Lemma 3.1
also gives $\delta_L(a)\ne0$. Thus the first-order calculation tests
the actual quotient on a neighbourhood of the fibre. The entries of
the last row below are in the corresponding prime fields.

| $p$ | $3$ | $7$ | $7$ | $19$ | $73$ | $73$ |
|---|---|---|---|---|---|---|
| $a$ | $-2$ | $0$ | $-2$ | $-2$ | $0$ | $-2$ |
| $L$ | $L_0$ | $L_0$ | $L_{1,1}$ | $L_{2,1}$ | $L_0$ | $L_{1,1}$ |
| $E(a)$ | $2$ | $6$ | $3$ | $13$ | $42$ | $70$ |

At $(p,a)=(7,-2)$ the chosen $L_{1,1}$ is an additional chart. Its
certificate passes the same tests as the other eight. The values above
can be checked by substituting $a$ into the corresponding arrays
`E`. For example, the trace chart in characteristic three gives
$E(-2)=2$, so the three specialized polynomials generate the unit ideal
even though the characteristic divides the order of the group.
Checking only these six parameters would leave the rest of the line
untested. The proof of Theorem 1.1 uses the global covers.

### Formal verification of the algebraic statement

The formal statement uses the image in $R$ of those polynomials $u$
for which $u$ and $\sigma u$ have equal residue. Every class has a
polynomial representative, so this is precisely $B$. The checked target includes $F\ne0$, $G=FH$, $H\mid\sigma H$ and smoothness of the
four tensor products as algebras over the respective prime fields.
The interpretation as a statement about affine schemes uses the usual
affine smoothness criterion.

The accompanying source is split between `formal/Statement.lean`
and `formal/Proof.lean`. Read them as a single module in that order.
The table gives the short names of the declarations in that module.

| Argument | Lean declaration |
|---|---|
| Integral model and action | `model`, `mem_invariants`, `sigma_nine` |
| Lifting and basis | `invariant_lift`, `invariantBasis`, `fiberPolyBasis_rank` |
| Determinant and cover | `JacobianAt.divides`, `smoothAt_of_jacobians` |
| Series comparison | `Expansion.fiberP_of_certificates` |
| Gap-two comparison | `Expansion.extraP_of_certificates` |
| Specializations | `six_local_checks`, `six_neighbourhoods` |
| Global calculation | `characteristic_identities`, `affine_smooth` |

The proof uses Lean 4.37.1 and the supplied mathlib lockfile.
The top-level theorem depends only on `propext`, `Classical.choice`
and `Quot.sound`. The formal check covers the algebraic claim.
The supplementary arithmetic checker can be run separately from the Lean proof.

## Acknowledgments

The author used OpenAI’s Codex to develop the argument, compute the polynomial certificates, formalize the algebraic theorem in Lean and prepare the manuscript. The author directed the investigation and selected the results for this preprint.

## References

[1] J. R. Doyle, H. Krieger, A. Obus, R. Pries, S. Rubinstein-Salzedo and L. W. West, [*Reduction of dynatomic curves*](https://arxiv.org/abs/1703.04172v2) (2017), Definitions 3.3 and 3.7, Theorem 10.1 and Question 10.2(1).
