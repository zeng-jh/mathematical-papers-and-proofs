# Density one for ordinary reduction over the connected monodromy field

Jinhong Zeng<br>
AI-generated preprint<br>
December 31, 2026 · Revised January 2, 2027

[PDF](paper.pdf) · [LaTeX source](build/main.tex) · [Verification scope](REVIEW.md) · [Lean sources and replay](formal/README.md)

**Abstract.** We prove the natural-density form of Serre's ordinary reduction conjecture. For every positive-dimensional abelian variety over a number field, the places of good ordinary reduction have natural and Dirichlet density one over its connected monodromy field. The key step compares two short intervals on a logarithmic scale. Divisibility of an exterior trace at a positive proportion of the larger primes forces integrality of a power trace at almost all the smaller primes. We derive this comparison from the GaussianModel estimates for averages of flags and use it to descend on the $p$-rank. For the Jacobian of $y^2=x^7-x-1$, we show separately that no extension of the rational numbers is needed.

## 1. Introduction

For the elliptic curve $y^2=x^3-x$, the ordinary primes have density $1/2$ over $\mathbf{Q}$ and density one over $\mathbf{Q}(i)$. Serre's ordinary reduction conjecture asks whether, for every abelian variety over a number field, one can achieve density one by passing to a single finite extension. We show that the connected monodromy field suffices and bound the number of exceptional places.

Let $A$ be an abelian variety of dimension $g>0$ over a number field $K$. At a place $v$ of good reduction and residue characteristic $p$, its reduction $A_v$ is ordinary if $\#A_v[p]\,(\overline{\mathbf{F}}_p)=p^g$. A single coefficient of the Frobenius polynomial detects this condition. At a place of norm $p$, ordinarity is equivalent to

$$
p\nmid\operatorname{tr}\bigl(\textstyle\bigwedge^g\operatorname{Frob}_v\bigr).
$$

Here Frobenius acts on a covariant Tate module away from $p$. When $g\ge3$ the Weil bound permits an increasing number of multiples of $p$ for this trace. Our argument uses what divisibility at one scale implies for the traces of powers at a second scale.

Write $G_{A,\ell}$ for the Zariski closure of the image of $\operatorname{Gal}(\overline K/K)$ on $V_\ell A=T_\ell A\otimes_{\mathbf{Z}_\ell}\mathbf{Q}_\ell$. For this paper take $\ell=101$. The preimage of $G_{A,\ell}^{\circ}$ fixes a finite extension $K^{\mathrm{conn}}/K$. A theorem of Serre [Pin, Theorem 3.6] identifies the same field for every auxiliary prime. The proof below needs only the definition at $101$. Over this extension the algebraic monodromy group is connected. For any finite extension $F/K$ write $\pi_F(x)$ for the number of finite places of $F$ of norm at most $x$, and $B_{A,F}(x)$ for the number of these where $A_F$ fails to have good ordinary reduction.

**Theorem 1.1 (Ordinary reduction).** For every $K$ and $A$ as above, put $F=K^{\mathrm{conn}}$. Then

$$
B_{A,F}(x)=o(x/\log x)\qquad(x\longrightarrow\infty).\tag{1.1}
$$

The good ordinary places of $A_F$ have natural and Dirichlet density one.

The field is fixed before the limit. The assertion includes all finite places of $F$ and applies to products without any simplicity or endomorphism hypothesis.

**Corollary 1.2.** Let $C$ be the smooth projective curve over $\mathbf{Q}$ with affine equation $y^2=x^7-x-1$. The rational primes of good ordinary reduction of $\operatorname{Jac}(C)$ have natural density one.

### 1.1 Origins and consequences

The conjecture in this form is usually attributed to Serre. Cantoral Farfán, Li, Mantovan, Pries and Tang [CLMPT, §1.1 and footnote 1] state the natural-density version and discuss its history, including the elliptic-curve case and the argument of Katz and Ogus for surfaces. Pink [Pin, §7] formulates the Dirichlet-density conjecture and the refinement specifying $K^{\mathrm{conn}}$, and establishes cases subject to restrictions on algebraic monodromy. For instance, his Theorem 7.1 excludes simple factors of type $C_r$ for $r\ge3$. The Jacobian in Corollary 1.2 has full symplectic similitude monodromy in dimension six.

The distinction between the two densities matters. For example, take all primes between $x_j$ and $2x_j$, with $x_j=\exp(2^j)$ and $j\ge1$. Their upper natural density among primes is positive, yet the sum of their reciprocals converges by the prime number theorem. Section 8 proves the density calculations for the elliptic curve at the start of the paper.

### 1.2 The method and its antecedents

We use the averaging theory of the *GaussianModel* library [GLN]. The relevant results concern a flow carrying Frobenius labels, digit readings attached to $\ell$-adic rows, and a nonlinear average of flags. A related descent by divisibility of coefficients appears in the same repository, in the file [`Ordinary/Density.lean`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Motives/AbelianVarieties/Shtukas/Abelian/ReferenceVariety/Ordinary/Density.lean), lines 78–136. Here we need a comparison starting from a single exceptional interval, without a density-one integrality hypothesis.

Two features of the averaging theory are essential. The squared norm of a suitable average is approximately constant across distant intervals. A second estimate compares the average at two points related by a power of an individual prime label. The latter estimate applies uniformly in the prime, but uses the same marking at the two points.

This restriction creates a difficulty. The set on which an exterior trace is divisible by the residue characteristic varies with the prime. We have no reason to suppose that its indicator obeys the required translation estimates. We instead choose a fixed family of small open sets on which the coefficient rows are independent. We show that its average has essentially maximal response to almost every label in a separate test interval. A positive-mass subset of that interval then determines the average well enough to detect all the translations we need.

### 1.3 Proof overview

**1. Pass from traces to ranks.** Section 2 identifies a power trace with a nontrivial denominator at each of the ranks to be excluded. In Section 3 we state the comparison between two intervals and deduce the theorem from it. A finite set of divisors keeps track of the possible powers. This part of the proof can be read independently of the averaging theory.

**2. Find an average with sharp norm.** Section 4 records the analytic inputs. In Section 5 we compare the first $N$ digits of a point on the circle and its multiple by $p$. At an auxiliary scale the information lost is $o(N)$. This lets us use an integral trace estimate before transferring the resulting norm bound to the required scale.

**3. Test an arbitrary positive proportion.** In Section 6 we remove small pieces of the fixed marking to bound its height. Adding small pieces in the test interval bounds the mean response from below. A Bessel inequality and connected monodromy control the upper tail and give a uniform estimate for the movement of the average.

**4. Compare the two intervals.** In Section 7 an integral first trace makes a translation nearly invisible at the larger primes. A denominator in a power trace makes that same translation separate a digit reading from the average at the smaller primes. The comparison estimate of [GLN] shows that these two phenomena cannot occur on sets of positive mass.

### 1.4 Conventions and verification status

We embed the number fields in $\overline{\mathbf Q}$ and put $G_E=\operatorname{Gal}(\overline{\mathbf Q}/E)$. We fix $\ell=101$ throughout the proof. All logarithms are natural unless a base is shown. Constants may depend on the fixed variety, the ground field and fixed auxiliary choices. In particular no rate uniform in the dimension is asserted.

Lean 4.34.1 checks Theorem 1.1 and its consequence with the field left unspecified. Appendix A identifies the averaging results of [GLN]. Appendix B describes the formal statement and the differences between the two proofs. The application to the septic in Corollary 1.2 uses a separate monodromy argument in Section 8.

## 2. Exterior traces and the $p$-rank

Let $F$ be a number field and let $A/F$ have dimension $g>0$. In this section connectedness is unnecessary. We omit a finite set $\Sigma$ of rational primes containing $\ell$, all primes at most $\binom{2g}{g}$, all primes ramified in the normal closure of $F$, and all primes below any place of bad reduction. We allow fixed finite enlargements of $\Sigma$.

For a degree-one place $v$ over $p\notin\Sigma$, let $\alpha_1,\ldots, \alpha_{2g}$ be the eigenvalues, with multiplicities, of arithmetic Frobenius on $V=V_\ell A$. For $1\le h\le g$ and $k\ge1$ put

$$
a_{h,k}(v)=e_h(\alpha_1^k,\ldots,\alpha_{2g}^k),\qquad
 c_{h,k}(v)=p^{-k}a_{h,k}(v),\tag{2.1}
$$

where $e_h$ is the elementary symmetric polynomial. Let $\chi$ be the $\ell$-adic cyclotomic character. The representation $\rho_h=(\bigwedge^h V)\otimes\chi^{-1}$ has trace $c_{h,k}(v)$ on the $k$th power of Frobenius, since $\chi(\operatorname{Frob}_v)=p$.

Good reduction identifies the prime-to-$p$ Tate modules by specialization. The characteristic polynomial is monic integral, the complex absolute values of its roots are $\sqrt p$, and the roots are paired under $\alpha\mapsto p/\alpha$. The pairing follows from a polarization over $F$ and the Weil pairing. An ample bundle over $F$ suffices, since we work on the rational Tate module. For these facts see [Mil, §§12, 16, 19, 20]. In particular

$$
a_{h,k}(v)\in\mathbf{Z},\qquad
 |a_{h,k}(v)|\le\binom{2g}{h}p^{kh/2}.\tag{2.2}
$$

We use rational integrality of $c_{h,k}$, equivalently integrality at $p$, since its only possible denominator is a power of $p$.

### 2.1 Unit roots

Choose a $p$-adic embedding of the splitting field and normalize the valuation by $v_p(p)=1$. All slopes $v_p(\alpha_j)$ lie in $[0,1]$ and the multiset is symmetric about $1/2$. Write $f(v)$ for the $p$-rank of $A_v$.

**Lemma 2.1.** Exactly $f(v)$ of the $\alpha_j$ are units. In particular $f(v)<i$ implies $c_{h,1}(v)\in\mathbf{Z}$ for every $i\le h\le g$, and $f(v)=g$ if and only if $p\nmid a_{g,1}(v)$.

*Proof.* Write $f=f(v)$. Multiplication by $p$ on $A_v(\overline{\mathbf{F}}_p)$ is surjective with kernel of order $p^f$. The geometric $p^j$-torsion therefore has order $p^{jf}$, exponent dividing $p^j$ and $p$-torsion of rank $f$. Its elementary divisors give $(\mathbf{Z}/p^j\mathbf{Z})^f$. Taking compatible bases identifies the union with $(\mathbf{Q}_p/\mathbf{Z}_p)^f$, with Frobenius acting by some $U\in\operatorname{GL}_f(\mathbf{Z}_p)$. Taking fixed points and using elementary divisors again gives

$$
v_p(\det(1-U^n))=v_p(\#A_v(\mathbf{F}_{p^n}))
                 =\sum_{j=1}^{2g}v_p(1-\alpha_j^n).
$$

No eigenvalue of $U$ is a root of unity, since the fixed groups are finite. The same holds for the $\alpha_j$ by their complex absolute values. For every unit $\beta$ in these two finite multisets choose a common $d\ge1$ with $v_p(\beta^d-1)>1/(p-1)$, first killing the residues and then taking sufficiently many $p$th powers. At $n=dp^a$ each such unit contributes $a+O(1)$ by the binomial theorem, and a nonunit contributes zero. Comparing the coefficients of $a$ proves the count, also when $f=0$.

If $h>f$, every $h$-fold product has positive valuation. Their sum is a rational integer, hence belongs to $p\mathbf{Z}$. When $f=g$ there is exactly one unit product of length $g$, so its residue cannot cancel.

∎

### 2.2 Detecting a nonintegral power trace

**Lemma 2.2.** The following tests hold for every $v$ under consideration.

**(i)** If $f(v)=h\ge1$, the reduced denominator of $c_{h,k}(v)$ is $p^k$ for every $k\ge1$.

**(ii)** If $f(v)=g-1$, the reduced denominator of $c_{g,k}(v)$ is $p^{k/2}$ for every even $k\ge2$.

**(iii)** If $f(v)=i-1$ with $1\le i<g$, there exists $2\le k\le\binom{2g}{i}$ with $c_{i,k}(v)\notin\mathbf{Z}$.

*Proof.* For (i) use the unique product of all unit roots, now raised to the $k$th power.

For (ii) remove the $g-1$ unit roots and their reciprocals multiplied by $p$. The two remaining roots $\alpha,\beta$ have intermediate slopes summing to one. The pair is stable under the local Galois group. Unequal slopes would make the valuation of $\alpha+\beta\in\mathbf{Q}_p$ strictly between zero and one. Consequently both slopes are $1/2$, $\alpha+\beta\in p\mathbf{Z}_p$, and $\alpha\beta/p\in\mathbf{Z}_p^\times$. Modulo the maximal ideal of the splitting field we have

$$
\frac{\alpha^2}{p}\equiv-\frac{\alpha\beta}{p}
               \equiv\frac{\beta^2}{p}.
$$

Thus for $k=2a$ the sum $(\alpha^k+\beta^k)/p^a$ reduces to twice a nonzero residue. The prime $p$ is odd. The two products using every unit and one of this pair therefore contribute a sum of valuation $a$. All other products contribute valuation at least $k$ after taking $k$th powers. This gives (ii).

For (iii) put $r_i=\binom{2g}{i}$. There is an intermediate slope since $f(v)<g$. The product of its root with all $i-1$ units, divided by $p$, is an eigenvalue of $\rho_i(\operatorname{Frob}_v)$ of negative valuation. If its matrix had integral power traces at $p$ for all $1\le k\le r_i$, Newton's identities would make all the characteristic coefficients integral at $p$, since $p>r_i$. This contradicts the negative valuation of a root of a monic polynomial over $\mathbf{Z}_p$. The first trace is integral by Lemma 2.1.

∎

The distinction between (ii) and (iii) matters. The first step of the descent below has only one known interval to work with. It uses every even power in a fixed finite list. Later steps may choose a power separately at each place.

### 2.3 An example of the second test

For the curve of Corollary 1.2 at $p=23$ the counts $\#C(\mathbf{F}_{23^j})$, $j=1,2,3$, are $24,546,12306$. They can be obtained by summing $1+\chi_j(x^7-x-1)$ over the field and adding the point at infinity, with $\chi_j$ the quadratic character extended by zero. Newton's identities and reciprocal pairing give

$$
P(t)=\det(1-t\operatorname{Frob}_{23})
   =1+8t^2+46t^3+184t^4+12167t^6.
$$

There are two unit roots, since $P(t)$ has degree two modulo $23$. The coefficient of $t^6$ in $P(t)P(-t)$ is $-a_{3,2}$. Thus $c_{3,1}=-2$ while $c_{3,2}=-1094/23$. An integral first trace at this place coexists with exactly the denominator predicted by Lemma 2.2(ii). A finite calculation of this kind detects the obstruction locally. Proposition 3.1 is what relates it to primes in a different interval.

## 3. From one exceptional interval to a contradiction

Write $m=[F:\mathbf{Q}]$. Given a property $P$ of degree-one places and $\lambda>0$, set

$$
M_\lambda(T;P)=\frac{1}{m}
 \sum_{\substack{p\notin\Sigma\\|\log p-T|<\lambda}}
 \frac{\log p}{p}\sum_{\substack{v\mid p\\Nv=p}}\mathbf 1_{P(v)} .\tag{3.1}
$$

The normalization by $m$ will arise from the distribution of Frobenius in Section 4. By the prime ideal theorem and partial summation, for fixed $\lambda$ we have

$$
M_\lambda(T;\text{all})\longrightarrow 2\lambda/m .\tag{3.2}
$$

Indeed, for $y=e^{T-\lambda}$ and $z=e^{T+\lambda}$ the main term before division by $m$ is $\int_y^z du/u$. The error is $o(1)$ since $z/y$ is fixed. Places of residue degree at least two in this range contribute $O_F(\sqrt z\log z/y)$.

### 3.1 The comparison of two intervals

**Proposition 3.1.** Suppose $G_{A,\ell}$ over $F$ is connected. Fix $1\le h\le g$, $k\ge2$ an integer, $0<\lambda\le 1/(100k)$ and $\delta>0$. Along any sequence $T\to\infty$ for which

$$
M_\lambda(kT;c_{h,1}\in\mathbf{Z})\ge\delta,\tag{3.3}
$$

we have

$$
M_\lambda(T;c_{h,k}\notin\mathbf{Z})\longrightarrow0 .\tag{3.4}
$$

The expression $c_{h,k}$ at the smaller primes uses the $k$th power of the Frobenius at the same degree-one place. There is no condition on the existence of places of norm $p^k$. For example, with $g=h=3$ and $k=2$, a positive mass of nonordinary places near $e^{2T}$ would force almost every place near $e^T$ to have rank at most one by Lemma 2.2. The proposition is proved in Section 7.

### 3.2 The finite set of scales

*Proof of Theorem 1.1 assuming Proposition 3.1.* Replace the ground field by $F=K^{\mathrm{conn}}$, so that the connectedness hypothesis holds. Define

$$
q=\operatorname{lcm}\{2,\ldots,\tbinom{2g}{g}\},\qquad
 D_i=2q^{g-1-i}\quad(0\le i<g).
$$

Use the finite sets

$$
\mathcal D_g=\{1\},\qquad
 \mathcal D_i=\{d\ge1:D_i\mid d,\ d\mid D_0\}\quad(0\le i<g).
$$

Take $\lambda=1/(100D_0)$. For every exponent $k$ used below we have $k\le D_0$, so this one width satisfies the comparison hypothesis.

Suppose (1.1) fails. Along a sequence $x\to\infty$ at least $\eta x/\log x$ places are exceptional for some $\eta>0$. At most $m\pi(\sqrt x)$ of them have residue degree at least two. Remove $\Sigma$ and the rational primes $p<\epsilon x$, which cost at most $O_{A,F}(1)+m\pi(\epsilon x)$ more places. With $\epsilon>0$ fixed sufficiently small, at least $(\eta/2)x/\log x$ exceptional degree-one places remain for large $x$. Each has weight at least $(\log x)/(mx)$. Cover $[\log(\epsilon x),\log x]$ by a bounded number of open intervals of radius $\lambda$. Some center $T_0=T_0(x)$ therefore gives

$$
\liminf_{x\to\infty} M_\lambda(T_0; f<g)>0
$$

along this sequence. In particular $T_0\to\infty$.

We claim by descending induction on $i$ that for each $d\in\mathcal D_i$

$$
\liminf_{x\to\infty}M_\lambda(T_0/d; f<i)>0 .\tag{3.5}
$$

The case $i=g$ has just been proved. Suppose $i\ge1$ and fix $d\in\mathcal D_{i-1}$. For any pair

$$
i\le h\le g,\qquad k\ge2,\qquad b=d/k\in\mathcal D_i ,
$$

the induction hypothesis at $b$ gives (3.3) at $T=T_0/d$, since $kT=T_0/b$ and $f<i$ implies $c_{h,1}\in\mathbf{Z}$. For this fixed pair the mass in (3.4) tends to zero.

Every place with $f\ge i-1$ is detected by one of these pairs. At $i=g$, take $h=g$ and $k=d$. This is an even exponent and $b=1$. Parts (i) and (ii) of Lemma 2.2 apply. At $i<g$, if $f\ge i$, take $h=f$ and $k=2$. If $f=i-1$, take $h=i$ and the exponent in part (iii). In these last two cases $k\mid q$. Since $D_{i-1}=qD_i$, the integer $d/k$ is divisible by $D_i$ and divides $D_0$, as required.

There are only finitely many pairs. Their union has mass tending to zero, so

$$
M_\lambda(T_0/d; f<i-1)\longrightarrow 2\lambda/m
$$

by (3.2). This is the induction step. At $i=0$ it asserts positive mass on the empty set. When $g=1$ the first step already has this consequence. The contradiction excludes every positive upper limit of $B_{A,F}(x)/(x/\log x)$, proving (1.1).

Finally $\pi_F(x)\sim x/\log x$. For $s>1$ partial summation expresses the exceptional Dirichlet series as

$$
\sum_{v\ \mathrm{exceptional}}(Nv)^{-s}
   =s\int_1^\infty B_{A,F}(x)x^{-s-1}\,d x .
$$

Above a fixed cutoff the integrand is bounded by $\epsilon s x^{-s}/\log x$ for any prescribed $\epsilon>0$. The integral of $s x^{-s}/\log x$ above that cutoff is asymptotic to $\log(1/(s-1))$ as $s\downarrow1$, by substituting $u=(s-1)\log x$. The exceptional series is thus little-oh of the series over all places, which has this same logarithmic asymptotic by the prime ideal theorem.

∎

## 4. Averages of flags and Frobenius labels

We now specify the external inputs to Proposition 3.1. They are taken from the library [GLN], with source locations in Appendix A. We use its flags through the identities and inequalities below. The operations on flags need not be linear. In particular, bounds involving arbitrary restrictions at a fixed point will be distinguished from comparisons across different points.

### 4.1 The flow and the prime measures

Write $G=G_{\mathbf{Q}}$ and $\Gamma=G_F$, so $[G:\Gamma]=m$. Let $I_p\triangleleft G$ be the closed normal subgroup generated by all inertia groups above $p$.

**Input 4.1 (Frobenius flow).** There is a group $Z$ with a proper bi-invariant metric, a left and right invariant Borel Haar measure $dz$, a continuous position homomorphism $t:Z\to\mathbf{R}$ with a central continuous real section, and a continuous surjective homomorphism $\gamma:Z\to G$. The image of $dz$ by $t$ is Lebesgue measure. Write $\mathcal{B}_\xi=\{z:\xi\le t(z)<\xi+1\}$. For every prime $p$ there is an auxiliary probability space of labels $u$ with measure $\nu_p$. For $\omega=(p,u)$ there is a measurable point $\theta_\omega\in Z$ with $t(\theta_\omega)=\log p$. The image of $\gamma(\theta_\omega)$ in $G/I_p$ is distributed as a Haar-random conjugate of arithmetic Frobenius.

Use the measure and notation

$$
\int b\,d\mu=\sum_p\frac{\log p}{p}\int b(p,u)\,d\nu_p(u),
 \qquad \zeta_z(\omega)=\theta_\omega z^{-1},\qquad
 L_z(b)=\int b(\zeta_z(\omega))\,d\mu(\omega).\tag{4.1}
$$

In the last expression $b$ is a function on $Z$. For bounded measurable $b$ of bounded position support, continuous almost everywhere,

$$
L_z(b)\longrightarrow L(b):=\int_Z b(\zeta)\,d\zeta
 \quad\text{uniformly as }t(z)\to\infty .\tag{4.2}
$$

We explain the distribution assertion in this formulation. The real section has trivial projection to the profinite group $G$. Consequently $\gamma$ maps the subgroup of position zero onto $G$. Translating by that subgroup shows that the image of the measure on any unit band is normalized Haar measure on $G$. The same argument applies to any position interval, with the factor given by its length.

The tower law of [GLN] gives the distribution of conjugates of a fixed representative by elements of $\mathcal{B}_0$ on measurable sets invariant under right multiplication by tower inertia. The latter maps into $I_p$, so this applies to inverse images of Borel sets of $G/I_p$. The conjugacy class of arithmetic Frobenius in this compact quotient is closed. The Frobenius property of the labels gives it probability one. Applying the law to this class first identifies the representative as a member of the class. Applying it to the other inverse images gives the stated distribution.

**Lemma 4.2.** At $p\notin\Sigma$, the labels with $\gamma(\theta_\omega)\in\Gamma$ are weighted by $\nu_p$ as one mass $1/m$ per degree-one place of $F$ above $p$, for any test of its Frobenius polynomial.

*Proof.* The subgroup $I_p$ acts trivially on the coset space and is contained in the kernel of $V$ on $\Gamma$. Indeed, $p$ is unramified in the normal closure of $F$ and $A$ has good reduction at *every* place above $p$. This applies to every conjugate inertia group, and then to the closed group they generate.

Fix a prime of $\overline{\mathbf Q}$ over $p$ and a Frobenius lift $\sigma$ there. The condition $a\sigma a^{-1}\in\Gamma$ says precisely that the right coset $\Gamma a$ is fixed under right multiplication by $\sigma$. The corresponding embedding of $F$ is $a^{-1}|_F$. The decomposition group acts on the embeddings with orbits indexed by the places over $p$, and here the orbit lengths are the residue degrees, since inertia acts trivially. Thus there is one fixed coset per degree-one place. The polynomial of $a\sigma a^{-1}$ on $V$ is the polynomial of that place by transport, unchanged under left multiplication of $a$ by $\Gamma$. Each coset has Haar mass $1/m$.

For fixed $p$ only finitely many polynomials occur on this part of the class. They can be distinguished there by reduction of the coefficients modulo a sufficiently high power of $\ell$. Thus the tests are Borel and can be imposed on $\theta_\omega$ itself. In a finite interval we also recover $p$ from $t(\theta_\omega)$. This proves the lemma even if $F/\mathbf{Q}$ is not normal.

∎

### 4.2 The average and its response

We recall the metric description to explain the normalization. A flag $Y$ is a decreasing family of subspaces indexed by the real line, in a lattice with a rank function. Its law $\mu_Y$ has finite second moment and tails $\mu_Y([s,\infty))=\operatorname{rk}Y(s)$. For two flags the joint law $\mu_{Y,P}$ has upper quadrant masses $\operatorname{rk}(Y(s)\cap P(t))$. Thus

$$
\lVert Y\rVert ^2=\int x^2\,d\mu_Y(x),\qquad
 \langle Y,P\rangle =\int xy\,d\mu_{Y,P}(x,y).
$$

The mean is the first moment. The squared distance is the integral of $(x-y)^2$ against the joint law, so

$$
d_2(Y,P)^2=\lVert Y\rVert ^2+\lVert P\rVert ^2-2\langle Y,P\rangle .
$$

There is also a nonnegative height $\operatorname{ht}(Y)$, possibly infinite on a general flag. Nonnegative scalars act homogeneously on size and pairing, and multiplying both flags by the same nonnegative scalar scales their distance by that scalar. A gate is an invertible change of finitely many digit coordinates acting on flags by an isometry. It fixes zero, preserves the norm and commutes with nonnegative scaling. The elementary digit flags used as inputs are neutral and have mean zero in the terminology of the library. We only use neutrality to specify the domain of the input estimates. A marking $M$ is a bounded measurable flag-valued function on $Z$ of bounded position support. For flags, measurability means strong measurability in the $d_2$ realization. The markings constructed below have finite range.

Let $\mathcal A_z M$ denote the flag average at parameter zero. One way to describe its construction is to fix a level $s$ and maximize

$$
\deg_M(U)-e^{t(z)}s\operatorname{rk}U
$$

over the admissible subobjects $U$ of the library. Here $\deg_M$ is the marked degree at scale $e^{t(z)}$, the sum of the local length contributions of the marks minus the height of $U$. The resulting flag selects a maximizing subobject at each level. The estimates below are the properties of that construction we use. Put

$$
H_z(Y)=e^{-t(z)}\operatorname{ht}(Y),\qquad
 a_z(\omega)=e^{t(z)}\frac{\log p}{p}\,d_p(u),
$$

where $d_p(u)$ is the measurable order of the prime divisor of the tower at $u$, positive $\nu_p$-almost everywhere. In integrals we set the response and distance integrands equal to zero on the null set where the order is not positive. For $a>0$ the library associates to the label $u$ a response $R_u(a,y,Y)$ and a distance $\Delta_u(a,Y,P)$. The response uses a local modification at order $a$ of the first flag in a pairing. This asymmetry accounts for the change in order in (4.9) below. Write

$$
\mathcal R_z(M,Y)=
 \int R_u\bigl(a_z(\omega),M(\zeta_z(\omega)),Y\bigr)\,d\mu(\omega).
$$

**Input 4.3 (Averaging and variation).** The average commutes with fixed gates, preserves the sites on which the inputs depend, and takes mean-zero inputs to mean-zero flags. If $Y=\mathcal A_z M$ and $Y'=\mathcal A_z M'$, then

$$
\begin{aligned}
 \lVert Y\rVert &\le L_z(\lVert M\rVert ),&
 d_2(Y,Y')&\le L_z(d_2(M,M')),\qquad \text{(4.3)} \\
\mathcal R_z(M,Y)&=\lVert Y\rVert ^2+H_z(Y),&
 \mathcal R_z(M',Y)&\le\langle Y',Y\rangle +H_z(Y).\qquad \text{(4.4)}
\end{aligned}
$$

The average has finite height. The upper variation inequality is

$$
\lVert Y'\rVert ^2-\lVert Y\rVert ^2
 \le 2\bigl(\mathcal R_z(M',Y)-\mathcal R_z(M,Y)\bigr)
       +L_z(d_2(M,M'))^2 .\tag{4.5}
$$

If two mean-zero markings use disjoint sets of digit sites, their averages add under addition of the markings and the squared norms of the averages add. This last assertion follows by disjoint-site factorization, since the cross pairing is the product of the means.

**Input 4.4 (Response inequalities).** For a fixed $u$, suppress the subscript $u$ for the moment. For $a>0$ the response is nonincreasing in $a$, is invariant under a simultaneous gate on both flags, and satisfies

$$
\begin{aligned}
 |R(a,y,Y)|&\le\lVert y\rVert \lVert Y\rVert ,&
 R(a,\alpha y,Y)&=\alpha R(\alpha a,y,Y)\quad(\alpha>0),\qquad \text{(4.6)} \\
|R(a,Y,y)-R(a,P,y)|&\le\Delta(a,Y,P)\lVert y\rVert ,\qquad \text{(4.7)} \\
|R(a,Y,y)-R(a,Y,y')|&\le\lVert Y\rVert d_2(y,y').\qquad \text{(4.8)}
\end{aligned}
$$

The nonnegative distance $\Delta(a,Y,P)$ is nondecreasing in $a$ and bounded above by $d_2(Y,P)$. For every $\varepsilon>0$,

$$
R(a,y,Y)\le R(\varepsilon a,Y,y)+\tfrac12\varepsilon\lVert Y\rVert ^2.\tag{4.9}
$$

The averages, normalized heights and the displayed response and distance integrands for measurable inputs are measurable.

We invoke the addition rule for squared norms only for disjoint *sites*. On disjoint sets of *labels* we may split the response integral at a fixed last argument, simply because $R(a,0,Y)=0$. These two observations will have different uses.

### 4.3 Digit readings and two Bessel inequalities

For row length $r$, the main register consists of $r$ independent uniform elements $x_j$ of $\mathbf{Z}/\ell^n\mathbf{Z}$, represented by $n$ digits each. A disjoint countable list of control digits is also available. A function of the controls is called finitary if it depends on only finitely many of them. For $b\in\mathbf{Z}_\ell^r$ put

$$
[b x]_n=\frac{(b x\bmod\ell^n)}{\ell^n}\pmod 1\quad\text{in }\mathbf{R}/\mathbf{Z}.
$$

We write $\mathsf m(b;\beta)$ for the normalized leading-digit flag at precision $N$ of $[b x]_n+\beta$, where $\beta$ is a finitary circle-valued control function. Write $\mathsf m(b)=\mathsf m(b;0)$. The dependence on $N,n$ is suppressed.

**Input 4.5 (Digit estimates).** The digit marking has norm at most one, uniformly bounded fourth moment and mean zero. With zero offset it uses only the main sites corresponding to nonzero coefficients. Suppose $\min_j v_\ell(b_j)\le a_0$ and $n\ge N+a_0$ with $N>0$. Then the first $N$ digits of the phase are uniform. The following estimates hold, with a constant $C$ depending on the digit construction.

**(i)** The digit flag differs by at most $C/\sqrt N$ in $d_2$ from $N^{-1/2}$ times the exact reading flag for the bin $\lfloor\ell^N x'\rfloor$, using the representative of the phase $x'$ in $[0,1)$. For two such uniform readings, if one bin is on a list of at most $b_0$ possibilities given the other, the distance of their exact reading flags is at most $2\sqrt{1+\log_\ell b_0}$.

**(ii)** A change of phase bounded everywhere by $e\ell^{-N}$ in circle distance changes the normalized flag by at most $Ce^{1/3}$ when both phases satisfy the preceding uniform variability condition.

**(iii)** An invertible integral change of the main coordinates is implemented by a gate, acting on rows by the inverse matrix. For a column $w\in\mathbf{Z}_\ell^r$ and a finitary integer control $u_0$, we use the gate $\tau_{w,u_0}$ depending on $w$ only modulo $\ell^n$, with action

$$
\tau_{w,u_0}\mathsf m(b)=\mathsf m\bigl(b;[u_0 b w]_n\bigr).
$$

Here the brackets on a scalar have the same normalized residue meaning.

**(iv)** Let $\beta_0$ be a uniform grid offset $j/\ell^N$ read from $N$ fresh control digits. If $P$ is supported on the main sites and $\lVert P\rVert \le B$, then for every auxiliary label $u$ and order $a>0$,

$$
R_u(a,P,\mathsf m(b;\beta_0))\le B(C+4)/\sqrt N .\tag{4.10}
$$

For (i), the exact flag is the flag associated to the finite partition by the reading. The distance bound is the finite-list conditional entropy estimate in [GLN]. The hypothesis on $b$ allows each step of size $\ell^{-N}$ to be realized by translating one coordinate, also after a control offset. For (iv), the functional $R_u(a,P,\cdot)$ is a pairing with bound $B$ in the sense required by the digit hiding theorem. It is unchanged by gates on the controls, since such gates fix $P$. The whole infinite control set is available and the fresh uniform offset has zero scrambling error.

Fix linearly independent rows $b_1,\ldots,b_s\in\mathbf{Z}_\ell^r$ over $\mathbf{Q}_\ell$. We will use the neighborhoods in their span given by

$$
\mathcal U_i=b_i+\ell\sum_{j=1}^s\mathbf{Z}_\ell b_j
 \qquad(1\le i\le s).\tag{4.11}
$$

**Input 4.6 (Bessel bounds).** For $N>0$ and $n\ge N+a$ with $a$ depending on the fixed tuple, set $e_N=C/\sqrt N$. Suppose $y=\mathsf m(b)$ is a zero-offset digit marking with varying row, and $U_i$ are disjoint measurable sets on which the row belongs to $\mathcal U_i$. For a bounded measurable strength $\kappa\ge0$ supported on their union, put

$$
B_N(l_1,\ldots,l_s)=\Big(\sum_i l_i^2\Big)^{1/2}+e_N\sum_i l_i .
$$

There are two estimates.

**(i)** On the flow, for $\kappa$ of bounded position support, put $l_i=L_z(\mathbf 1_{U_i}\kappa)$. Then

$$
\lVert \mathcal A_z(\kappa y)\rVert \le B_N(l_1,\ldots,l_s).\tag{4.12}
$$

**(ii)** On a finite prime window at fixed $z$ take the sets and strengths directly on the label space, and put $l_i=\int_{U_i}\kappa\,d\mu$. For any finite-height flag $Y$,

$$
\int R_u(a_z(\omega),\kappa(\omega)y(\omega),Y)\,d\mu(\omega)
 \le B_N(l_1,\ldots,l_s)\lVert Y\rVert +H_z(Y).\tag{4.13}
$$

The row markings are assumed measurable in each case.

These are the staircase theorem of [GLN] followed by its respective Bessel inequalities. The staircase consists of a common auxiliary flag and orthogonal comparison flags of norm at most one. After the common flag is added, every mark from $\mathcal U_i$ is within $e_N$ of the $i$th comparison with that same addition. This is precisely the approximation required in both inequalities. For (4.13) take the finite weights $\log p/p$ on the window and zero outside, with positive scale $e^{t(z)}$. The associated order is $a_z(\omega)$ on the window. Thus the strength in (ii) may depend on $u$ even when it does not come from a function of $\theta_\omega$.

### 4.4 Two uniform comparisons

We describe the regularity needed to move between bands. In the notation of [GLN], a marking is *Fine* at level $J$ relative to an open normal subgroup $H\subset G$ if it satisfies the following conditions. Its values are neutral and centered with fourth moment at most $J$, and its support lies in $|t|\le\log J$. The fixed field of $H$ has normalized genus at most $J$ and $I_p\subset H$ for $p>J$. Finally, $d_2(M(\zeta u'),M(\zeta))$ is bounded by an integrable function of $\zeta$ of integral at most $e^{-\sqrt J}$, simultaneously for $|t(u')|\le e^{-J}$ and $\gamma(u')\in H$. We use only the genus bound recorded in Section 5.

**Input 4.7 (Norm and translation estimates).** For all sufficiently large integers $J$ and every such $H,M$, writing $Y(z)=\mathcal A_z M$, there is a number $b_{J,M}$ such that

$$
\sup_{\xi\ge(\log J)^2}
 \int_{\mathcal{B}_\xi}\big|\lVert Y(z)\rVert ^2-b_{J,M}\big|\,d z=o(1)
 \quad(J\to\infty)\tag{4.14}
$$

with a uniform error. There is also an absolute exponent $C_1$ for the chosen tower such that, for all sufficiently large $J$, all such $H,M$, all $\xi\ge(\log J)^2$, every $p$ with $I_p\subset H$ and every integer $j\ge0$,

$$
\int_{\mathcal{B}_\xi}\int
 \Delta_u\bigl(B_z(\omega),Y(z),Y(z\theta_\omega^{\,j})\bigr)
 \,d\nu_p(u)\,d z\le J^{-1},
 \qquad B_z(\omega)=J^{-C_1}e^{t(z)}\log p\,d_p(u).\tag{4.15}
$$

In (4.15) the prime may vary with $J$, and the distance is integrated over $z$ and the auxiliary labels at that prime. For the exchange in Section 7 it suffices that $B_z(\omega)>0$ almost everywhere. We use the integrated bound without any pointwise estimate for the distance.

## 5. The coefficient lattice and a sharp lower bound

Assume from now on that the algebraic monodromy group over $F$ is connected. We construct a row on $G$ which serves two purposes. Its untwisted trace supplies a norm estimate, and its twist reads every quantity in (2.1) after a suitable translation.

### 5.1 The translate lattice

Let

$$
W=\bigoplus_{h=1}^g\bigwedge^h V,\qquad
 \varphi(\sigma)=
 \begin{cases}
  \operatorname{tr} W(\sigma)&\sigma\in\Gamma,\\
  0&\sigma\notin\Gamma .
 \end{cases}
$$

Take the $\mathbf{Z}_\ell$-span $\Lambda$ of the functions $\sigma\mapsto\varphi(\sigma u)$, $u\in G$. Each translate is supported on one right coset $\Gamma u^{-1}$. On identifying that coset with $\Gamma$, the functions obtained there are the translates of the character of $W$. They lie in the finite span of matrix entries on a stable integral lattice, so their span is free of some finite rank $s$. The rank is positive since $\varphi(1)=\dim W$. The $m$ cosets give a direct sum of $m$ such blocks, of total rank $r=ms$.

Choose a basis block by block and let $b(\sigma)$ be its evaluation row. Right translation $u\cdot\psi(\sigma)=\psi(\sigma u)$ gives a representation $D:G\to\operatorname{GL}_r(\mathbf{Z}_\ell)$ with

$$
b(\sigma u)=b(\sigma)D(u),\qquad b(\sigma)q_0=\varphi(\sigma),\tag{5.1}
$$

where $q_0$ is the column of $\varphi$. Evaluation at finitely many points embeds the rational function space $\Lambda\otimes\mathbf{Q}_\ell$ into a finite-dimensional coordinate space. Solving there proves continuity of $D$. For $p\notin\Sigma$ the group $I_p$ acts trivially on the cosets and on the translated matrix coefficients, since all its conjugates act trivially on $V$. Thus $D$ is unramified outside a fixed finite set. Every row $b(\sigma)$ has the same minimum valuation of its entries as $b(1)$, by invertibility over $\mathbf{Z}_\ell$.

Put $b^*(\sigma)=\chi(\sigma)^{-1}b(\sigma)$. Each row in either family has nonzero entries only in its own coset block.

**Lemma 5.1.** Haar-almost every $s$-tuple in $\Gamma$ gives independent rows in the identity block for $b^*$. The same holds in each coset in its own block.

*Proof.* On $\Gamma$ the coordinates of $b$ are regular functions of the entries of the given representation on $V$. Every finite-index subgroup of $\Gamma$ has Zariski-dense image in the same algebraic group. Indeed, finitely many translates of its closure cover the connected algebraic group, which is irreducible. Every nonempty open set of $\Gamma$ contains a coset of an open subgroup. Thus its rows span the whole block, since a linear combination vanishing there would vanish identically.

If the preimage of a proper row subspace has positive measure, choose one of smallest dimension. Its translates by $D(\Gamma)$ have preimages of the same positive measure, and two distinct translates intersect in a subspace with null preimage. Thus there are finitely many translates. The stabilizer is closed and of finite index, hence open. Any point of the preimage then belongs to a whole open coset in the preimage, a contradiction. Successive conditioning on the previous rows now proves the assertion. Translation gives the same argument on other cosets, and multiplying rows by nonzero scalars does not change independence.

∎

**Lemma 5.2.** There are a fixed power $C_0$ of $\ell$ and continuous integral columns $w_h(\tau)$ supported on the identity block, for $\tau\in\Gamma$ and $1\le h\le g$, such that

$$
b^*(\sigma)w_h(\tau)=C_0\operatorname{tr}\rho_h(\sigma\tau)
 \qquad(\sigma,\tau\in\Gamma).\tag{5.2}
$$

*Proof.* Let $E\subset\operatorname{End}(W)$ be the $\mathbf{Q}_\ell$-span of the matrices $W(\sigma)$, $\sigma\in\Gamma$. It is a unital algebra. The radical $I$ of the pairing $(B,C)\mapsto\operatorname{tr}(BC)$ on $E$ is a two-sided ideal. For $B\in I$, all positive power traces vanish, so Newton's identities imply that $B$ is nilpotent. The element $BW(\tau)$ also belongs to $I$, and its restriction to each exterior summand is nilpotent. In particular

$$
B\longmapsto\operatorname{tr}\bigl((BW(\tau))|_{\wedge^h V}\bigr)
$$

kills $I$. By nondegeneracy on $E/I$ this functional is represented by trace pairing against an element of $E$. Evaluating at $W(\sigma)$ shows that the individual translated exterior character is a linear combination of translates of the total character. Extending by zero gives a column on the identity block.

Solve for its coordinates at one fixed independent tuple of evaluations. They depend continuously on $\tau$ and have bounded denominators by compactness. Multiply by $\chi(\tau)^{-1}$ and clear denominators by one power $C_0$ for all $h$. The factor $\chi(\sigma)^{-1}$ in the row supplies the other part of the twist.

∎

### 5.2 Calibrating the twist

A step strength is a fixed nonnegative linear combination of indicators of sets $t(\zeta)\in I$, $\gamma(\zeta)\in U$, with $I$ a bounded interval and $U$ clopen in $G$. For such $\kappa$ define

$$
y(\zeta)=\mathsf m\bigl(b^*(\gamma(\zeta))\bigr),\qquad
 Y_\kappa(z)=\mathcal A_z(\kappa y).
$$

Throughout the next two sections $N\to\infty$ and

$$
10N\le n\le K_0N,\qquad J=n^3,\qquad \xi\ge(\log J)^2\tag{5.3}
$$

for fixed $K_0$. An error $o_{L^1}(1)$ has integral of its absolute value tending to zero on $\mathcal{B}_\xi$, uniformly in $n,\xi$ in (5.3). A one-sided bound with this error means that the positive part of its violation is $o_{L^1}(1)$.

**Lemma 5.3.** For each fixed step strength $\kappa$, the marking $\kappa y$ is Fine at level $J$ for large $N$, with a subgroup containing $I_p$ for every $p$ outside a fixed finite set.

*Proof.* Intersect the kernels of $D$ and $\chi$ modulo $\ell^n$ with an open normal subgroup detecting all the fixed clopen sets of $\kappa$. The resulting $H$ has index at most $C'\ell^{n(r^2+1)}$ and is unramified outside a fixed finite set $S$. The normalized genus $1+\log(\operatorname{rd}(E_H))$, where $\operatorname{rd}$ denotes root discriminant and $E_H$ is the fixed field, is bounded by

$$
1+\sum_{p\in S}\log p+\log[G:H]=O(n)
$$

by the discriminant estimate in [GLN]. This is at most $J$ eventually, and $J$ eventually exceeds every prime of $S$.

The marks have finite range by reduction modulo $\ell^n$. Their fourth moments are bounded in terms of the fixed strengths, and their position support is fixed. Under a right translation from the definition of Fine, the coefficient row does not change modulo $\ell^n$. Only the interval endpoints can change the strength. A constant times the indicator of their $e^{-J}$-neighborhoods bounds the displacement for every allowed translation, with integral $O_\kappa(e^{-J})\le e^{-\sqrt J}$ for large $J$.

∎

**Input 5.4 (Weak norm bound for an integral coefficient).** Consider a continuous integral action $D$ of rank $r$ on $G$, unramified outside finitely many primes. Suppose the translates of $q_0$ generate the lattice, the single nonzero type $b(1)$ has translates separating columns, and the values $b(1)D(\gamma(\theta_\omega))q_0$ are rational integers of absolute value at most $p^C$ for almost every $u$ at each sufficiently large $p$. For the row $b(\sigma)=b(1)D(\sigma)$, a fixed step strength $\kappa$ and the zero offset, the weak bound of [GLN] gives

$$
\lVert \mathcal A_z\bigl(\kappa\,\mathsf m(b\circ\gamma)\bigr)\rVert
 \ge L_z(\kappa)/\sqrt r-o(1)
 \quad\text{for }t(z)\ge n^{1/4},\quad 10N\le n\le K_0N .\tag{5.4}
$$

This is the single-type, fixed-strength specialization. The primewise hypothesis implies the weighted almost-integrality hypothesis there, since eventually every prime in any fixed-width logarithmic interval is good for this test. The step strength fits a fixed bound on its size and number of unit intervals, and its position support lies in $|t|\le N^{1/20}$ eventually.

**Proposition 5.5.** For every fixed step strength,

$$
\lVert Y_\kappa(z)\rVert ^2\ge L(\kappa)^2/(ms)-o_{L^1}(1).\tag{5.5}
$$

*Proof.* In (5.1) the column $q_0$ is cyclic by construction and evaluation separates functions. The untwisted scalar is zero outside $\Gamma$. Inside $\Gamma$ it is a sum of integral exterior traces at one degree-one place by Lemma 4.2, bounded by a fixed power of $p$ by (2.2). We may therefore apply (5.4) to the untwisted marks.

First work on $\mathcal{B}_{\sqrt n}$. For almost every active label, $\chi(\gamma(\theta_\omega))=p$ and

$$
b^*(\gamma(\zeta_z(\omega)))
   =\chi(\gamma(z))\,p^{-1} b(\gamma(\zeta_z(\omega))).
$$

At fixed $z$ one scalar gate removes the common unit $\chi(\gamma(z))$. The resulting phase $x'$ and the untwisted phase are related by multiplication by $p$ on the circle. This follows exactly by reducing the rows modulo $\ell^n$.

If the bin of $x'$ is $a$ at precision $N$, the bin of $px'$ has the form $pa+j\bmod\ell^N$ with $0\le j<p$. Both readings are uniform, since the minimum entry valuation of the rows is fixed and $n-N$ tends to infinity. By Input 4.5(i) the normalized flags are within

$$
\frac{2C+2\sqrt{1+\log_\ell p}}{\sqrt N}=o(1)
$$

uniformly on the active labels of this band, where $\log p=\sqrt n+O_\kappa(1)$. The phases themselves need not be close. Gate equivariance and (4.3) give the same comparison of norms up to the bounded factor $L_z(\kappa)$. Equations (5.4) and (4.2) now give the required lower bound on this band.

By Lemma 5.3, (4.14) applies to the *twisted* marking. Since $\sqrt n\ge(\log J)^2$ eventually, its common comparison number is at least $L(\kappa)^2/(ms)-o(1)$. A second application of the same bound, with the same marking, gives (5.5) on all the bands in (5.3).

∎

## 6. Concentration of the response

We construct one average $Y(z)$ which will be used at both ends of (4.15). The aim is to control its displacement under a gate even when the only direct information about that gate comes from a small positive proportion of the labels.

### 6.1 A frame in a single coset

In each coset choose $s$ independent rows of $b^*$ and disjoint clopen neighborhoods of the corresponding points, small enough that the $i$th row stays in $\mathcal U_i$ of (4.11) for that tuple. This is possible by continuity and inversion in the span of the tuple. We call such a list of cells a frame. Use each cell in the position interval $[1/2,1)$, with constant strength making its integral one. The resulting step strength on the identity coset is denoted by $\kappa_0$. Write

$$
Y(z)=Y_{\kappa_0}(z),\qquad H(z)=H_z(Y(z)).
$$

In particular $L(\kappa_0)=s$.

**Lemma 6.1.** For every fixed step strength $\kappa$ supported on $\gamma^{-1}(\Gamma)$,

$$
\lVert Y_\kappa(z)\rVert ^2\ge L(\kappa)^2/s-o_{L^1}(1).\tag{6.1}
$$

Moreover $\lVert Y(z)\rVert ^2=s+o_{L^1}(1)$.

*Proof.* Put $l=L(\kappa)$. Add the frames in the other $m-1$ cosets, scaling each of their $s$ cells to mass $l/s$. The total strength has mass $ml$, and (5.5) gives a squared norm at least $ml^2/s-o_{L^1}(1)$. For every added frame, (4.12) and (4.2) give an upper bound $l/\sqrt s+o(1)$ for its norm, uniformly in $z$ on these bands.

The row in each coset uses only the main digit sites of its own block, with zero control offset. The site map is injective. Split off one coset at a time from the union of the others. Input 4.3 gives additivity of the squared norms at every such step. Subtracting the $m-1$ upper bounds proves (6.1). For $\kappa_0$, the same Bessel bound gives the matching upper bound $\sqrt s+o(1)$.

∎

### 6.2 Deleting and adding small intervals

For each $z$ use the test set

$$
\mathcal{T}_z=\{\omega:|\log p-t(z)|<1/4,\
                    \gamma(\zeta_z(\omega))\in\Gamma\}.
$$

It comes from the fixed strength $\kappa_1(\zeta)=\mathbf 1_{\{|t(\zeta)|<1/4,\ \gamma(\zeta)\in\Gamma\}}$ with $L(\kappa_1)=W_0=1/(2m)$. Its support is disjoint from that of $\kappa_0$. For every label put

$$
y_{z,\omega}=y(\zeta_z(\omega)),\qquad
 R_z(\omega)=R_u(a_z(\omega),y_{z,\omega},Y(z)).
$$

We integrate $R_z$ only on the test set and use the null-set convention of Section 4.

**Lemma 6.2.** We have $H(z)=o_{L^1}(1)$ and

$$
\int_{\mathcal{T}_z}R_z(\omega)\,d\mu(\omega)\ge W_0-o_{L^1}(1).\tag{6.2}
$$

*Proof.* Partition the position interval of the frame into $j$ equal parts. Write $\kappa_0=\sum_i\kappa^{(i)}$ for the disjoint pieces and $l_i=L(\kappa^{(i)})=s/j$. Delete just the $i$th piece. Since the marks have norm at most one, the input cost in (4.5) is at most $L_z(\kappa^{(i)})^2$. The deleted response is exactly the difference of the two responses at $Y(z)$, so

$$
\begin{aligned}
 2\mathcal R_z(\kappa^{(i)}y,Y(z))
 &\le \lVert Y(z)\rVert ^2-\lVert Y_{\kappa_0-\kappa^{(i)}}(z)\rVert ^2
             +L_z(\kappa^{(i)})^2\\
 &\le 2l_i+(1-1/s)l_i^2+o_{L^1}(1)
\end{aligned}
$$

by (6.1). Sum over $i$ and use (4.4). The left side becomes $2(\lVert Y(z)\rVert ^2+H(z))$. For each fixed $j$ the upper limit of the band integral of $H$ is therefore at most $(1-1/s)s^2/(2j)$. Let $j\to\infty$ and use $H\ge0$.

Now partition the test interval instead, with corresponding pieces $\beta_i$ of $\kappa_1$, each of mass $w=W_0/j$. Add one piece to the original frame. This time (4.5) gives

$$
\begin{aligned}
 2\mathcal R_z(\beta_i y,Y(z))
 &\ge\lVert Y_{\kappa_0+\beta_i}(z)\rVert ^2-\lVert Y(z)\rVert ^2-L_z(\beta_i)^2\\
 &\ge 2w-(1-1/s)w^2-o_{L^1}(1).
\end{aligned}
$$

The response on each new label is taken at the original order $a_z(\omega)$ because the added strength is one. The summed quadratic loss is at most $W_0^2/j$. Again take the precision limit at fixed $j$ before sending $j$ to infinity. This gives (6.2).

∎

### 6.3 Finding independent rows in a restricted set

**Lemma 6.3.** For each $\delta>0$ there is a finite list of frames in $\Gamma$ and a number $r_\delta>0$ with the following property for all sufficiently large $t(z)$. Every measurable subset $B$ of $\mathcal{T}_z$ of $\mu$-mass at least $\delta$ meets each cell of some frame in mass at least $r_\delta$. A label belongs to a cell according to $\gamma(\zeta_z(\omega))$.

*Proof.* The image measure of the test labels on $\Gamma$ converges on fixed clopen sets to $W_0$ times normalized Haar measure, uniformly as $t(z)\to\infty$, by (4.2). The corresponding $s$-fold product measures converge on finite unions of clopen rectangles. Almost every limiting tuple is independent by Lemma 5.1. Each independent tuple has a clopen product neighborhood satisfying the frame condition for its own central rows. By inner regularity and compactness, finitely many of these rectangles cover all but mass less than $\delta^s/4$ of the limiting product measure. The uncovered mass for the test labels is then less than $\delta^s/2$ for all sufficiently large $t(z)$.

The product of the restricted measures on $B$ has mass at least $\delta^s$ and is dominated by the full product measure. If the list has length $a$, one rectangle therefore captures restricted product mass at least $\delta^s/(2a)$. Every factor is bounded by the uniformly bounded test mass. This gives a common positive lower bound on each factor. If the mass condition is eventually impossible there is nothing to prove.

∎

### 6.4 Absolute concentration and movement under gates

**Proposition 6.4.** In the range (5.3),

$$
E(z):=\int_{\mathcal{T}_z}|R_z(\omega)-1|\,d\mu(\omega)
       =o_{L^1}(1).\tag{6.3}
$$

*Proof.* Fix $\eta,\delta>0$. Suppose that the set $B$ of test labels where $R_z>1+\eta$ has mass at least $\delta$. Apply Lemma 6.3 and write $B_i$ for its intersections with the selected cells, $r_*=r_\delta$. Set $\alpha=r_*/\mu(B_i)$ on $B_i$ and zero elsewhere. The sets are disjoint, $0\le\alpha\le1$, and every selected cell has weighted mass $r_*$. By (4.6) and the decrease of response with the order,

$$
R_u(a,\alpha y,Y)\ge\alpha R_u(a,y,Y).
$$

At $\alpha=0$ this follows from the norm bound. Apply (4.13) at this fixed $z$ on the finite window $t(z)-1/2\le\log p<t(z)+1/2$. We obtain

$$
(1+\eta)s r_*
 \le\int R_u(a_z(\omega),\alpha y_{z,\omega},Y(z))\,d\mu(\omega)
 \le r_*(\sqrt s+s e_N)\lVert Y(z)\rVert +H(z),\tag{6.4}
$$

where the integral is over the window and the strength vanishes off the selected sets. The staircase estimates hold simultaneously because there are only finitely many frames for this $\delta$.

The last expression tends to $s r_*$ in band measure by Lemmas 6.1 and 6.2. Thus the set of $z$ where the assumed upper tail has mass at least $\delta$ has vanishing band measure. Both the test mass and $|R_z|$ are uniformly bounded by (4.2), (4.3) and (4.6). Letting $\delta$ and $\eta$ decrease proves that the integral of $(R_z-1)_+$ on the test labels is $o_{L^1}(1)$. Now use $|R_z-1|=2(R_z-1)_++1-R_z$, (6.2), and $\mu(\mathcal{T}_z)=W_0+o(1)$ to conclude.

∎

**Proposition 6.5 (Uniform movement bound).** Fix $\delta>0$ and let $\epsilon_N\to0$. Suppose at $z$ that a gate $\tau$ satisfies

$$
d_2(\tau y_{z,\omega},y_{z,\omega})\le\epsilon_N
$$

on a subset of $\mathcal{T}_z$ of mass at least $\delta$ specified by a Borel condition on $\theta_\omega$. Then $d_2(\tau Y(z),Y(z))$ is bounded by a common nonnegative function of $z$ that is $o_{L^1}(1)$ in (5.3). The bound is independent of the subset and the gate.

*Proof.* At fixed $z$ select cells and weights as in the preceding proof, now using the given subset in place of the high-response set. Since $\theta_\omega=\zeta_z(\omega)z$, the weights are values of a bounded measurable function on the flow, supported in the test interval. We use $\alpha$ also for this function. Define $P=\mathcal A_z(\alpha y)$. This is an ordinary marking at this single $z$, even if the restricting condition involves a set of positions of Lebesgue measure zero.

By (4.12), $\lVert P\rVert \le r_*(\sqrt s+s e_N)$. Equation (4.4) and the same scaling inequality give

$$
\langle P,Y(z)\rangle
 \ge\mathcal R_z(\alpha y,Y(z))-H(z)
 \ge s r_*-E(z)-H(z).
$$

Putting $Q=r_*^{-1}P$ and expanding the squared distance yields

$$
d_2(Q,Y(z))^2
 \le \big|\lVert Y(z)\rVert ^2-s\big|
     +(\sqrt s+s e_N)^2-s+2(E(z)+H(z))/r_* .\tag{6.5}
$$

The right side is a nonnegative measurable function independent of the choices. Its integral tends to zero uniformly on the bands. By gate equivariance and (4.3), the movement of $P$ is at most $s r_*\epsilon_N$. The triangle inequality now gives

$$
d_2(\tau Y(z),Y(z))\le 2d_2(Q,Y(z))+s\epsilon_N .
$$

Use the square root of the right side of (6.5) for the first distance, and Cauchy–Schwarz on the unit band. This proves the assertion without choosing the cells measurably in $z$.

∎

The high-response test in (6.4) can depend on the auxiliary label $u$. In Proposition 6.5 the restriction instead comes from $\theta_\omega$, allowing an average on the flow. Neither restriction has to be Fine. The only marking needed in the translation estimate (4.15) is the fixed frame $\kappa_0 y$.

## 7. Proof of the comparison of two intervals

*Proof of Proposition 3.1.* Fix $h,k,\lambda,\delta$ as in the proposition, and take a sequence satisfying (3.3). For each center $T$ choose

$$
X=\exp(kT+2),\qquad N=\left\lfloor\frac{\log_\ell X}{10k}\right\rfloor,
 \qquad n=\left\lceil(g+5)\log_\ell X\right\rceil,\qquad J=n^3 .\tag{7.1}
$$

Then $10N\le n\le K_0N$ for some fixed $K_0=K_0(g,k)$, eventually. All intervals used for $t(z)$ below lie in unit bands beginning above $(\log J)^2$. Use the same $Y(z)$ from Section 6 for both intervals.

**The larger primes.** Let $\mathcal{P}_+$ consist of the labels $\omega=(q,u)$ with $|\log q-kT|<\lambda$, $\gamma(\theta_\omega)\in\Gamma$ and $c_{h,1}\in\mathbf{Z}$ at the associated place. We impose the Frobenius condition on the true class modulo $I_q$, discarding null sets. By Lemma 4.2 this is a Borel restriction on $\theta_\omega$ and $\mu(\mathcal{P}_+)\ge\delta$. Consider

$$
Z_+=\{z:\gamma(z)\in\Gamma,\ |t(z)-kT|<1/8\}.
$$

Every label in $\mathcal{P}_+$ is a test label for each $z\in Z_+$.

For such $z$ take the column $w_h(\gamma(z))$ of Lemma 5.2. For brevity set

$$
F_h(z)=\sup_{0\le u_0\le X}
 d_2\bigl(\tau_{w_h(\gamma(z)),u_0}Y(z),Y(z)\bigr),
$$

where the supremum is over finitary integer functions of the controls. There are countably many such functions, since the digit alphabet is finite and the control sites are countable. For each of them the gate depends only on the column modulo $\ell^n$, so $F_h$ is measurable. We extend it by zero off $Z_+$.

The scalar read by this gate on a label of $\mathcal{P}_+$ is

$$
b^*(\gamma(\theta_\omega z^{-1}))w_h(\gamma(z))
   =C_0\operatorname{tr}\rho_h(\gamma(\theta_\omega))=C_0 c_{h,1}\in\mathbf{Z} .\tag{7.2}
$$

Its ordinary absolute value is $O_{A,g}(X^{g/2})$ by (2.2). For any of the controls in the supremum the distance of the added phase from zero is at most $O_{A,g}(X^{1+g/2}/\ell^n)$. This is $o(\ell^{-N})$ by (7.1). Input 4.5(ii) therefore bounds the individual movements by a common $o(1)$. Applying Proposition 6.5 to the positive mass in $\mathcal{P}_+$ gives

$$
\int_{Z_+}F_h(z)\,d z=o(1).\tag{7.3}
$$

**The smaller primes.** Let $\mathcal{P}_-$ consist of the labels $\omega=(p,u)$ with $|\log p-T|<\lambda$, $\gamma(\theta_\omega)\in\Gamma$ and $c_{h,k}\notin\mathbf{Z}$, again restricted to the true class. Put

$$
Z_-=\{z:\gamma(z)\in\Gamma,\ |t(z)-T|<\lambda\}.
$$

Every such $\omega$ belongs to $\mathcal{T}_z$ for every $z\in Z_-$. Set $z'=z\theta_\omega^{\,k-1}$. Then $\gamma(z')\in\Gamma$ and

$$
|t(z')-kT|\le |t(z)-T|+(k-1)|\log p-T|<k\lambda\le1/100.
$$

Thus $z'\in Z_+$. At the small-prime mark $y=y_{z,\omega}$ the column of the gate based at $z'$ now reads

$$
\begin{aligned}
 r'&=b^*(\gamma(\theta_\omega z^{-1}))w_h(\gamma(z'))\\
   &=C_0\operatorname{tr}\rho_h(\gamma(\theta_\omega^{\,k}))=C_0c_{h,k}.
\end{aligned}\tag{7.4}
$$

The order of multiplication matters here. The cancellation $(\theta_\omega z^{-1})(z\theta_\omega^{\,k-1})=\theta_\omega^k$ does not require commutativity.

Write $r'=a'/D'$ in lowest terms with $D'>0$. Since $C_0$ is a power of $\ell$ and $p\ne\ell$, (2.1) and (2.2) give

$$
p\le D'\le p^k\le X,\qquad p\gg_k X^{1/k},\qquad
 |r'|\ll_{A,g}X^{g/2}.\tag{7.5}
$$

Let $b'$ represent $r'$ modulo $\ell^n$. The integer $j'$ defined by $D'b'=a'+j'\ell^n$ is prime to $D'$, and

$$
[r']_n=j'/D'+r'/\ell^n\pmod1 .
$$

Choose a uniform grid offset $\beta_0$ from $N$ fresh control digits. For each value of the offset choose the integer $0\le u_0<D'$ so that $u_0j'/D'$ is a nearest grid point of denominator $D'$ to $\beta_0$ on the circle. This is a finitary control allowed in $F_h(z')$. The actual phase shift differs from $\beta_0$ by at most

$$
\frac1{2D'}+\frac{D'|r'|}{\ell^n}=o(\ell^{-N}).\tag{7.6}
$$

To see uniformity, multiply the first term by $\ell^N$ and use $p\gg_k X^{1/k}$ to get $O_k(X^{-9/(10k)})$. The corresponding bound for the second term follows from $\ell^N D'|r'|/\ell^n\ll_{A,g}X^{1/(10k)+1+g/2-(g+5)}$.

**Hiding the reading.** Write $\tau=\tau_{w_h(\gamma(z')),u_0}$ and $P=Y(z')$. By (7.6) and Input 4.5, $\tau y$ is $o(1)$ in $d_2$ from the mark with offset $\beta_0$. The flag $P$ has bounded norm by (4.3) and depends only on the main sites by Input 4.3. Therefore, for every $a'>0$,

$$
\begin{aligned}
 R_u(a',P,y)
 &=R_u(a',\tau P,\tau y)\\
 &\le R_u(a',P,\tau y)+d_2(\tau P,P)\lVert y\rVert \\
 &\le F_h(z')+o(1).
\end{aligned}\tag{7.7}
$$

The second line uses (4.7). The last uses (4.8) and (4.10). The control chosen here may depend on $p,u,z$. It has disappeared from the bound that we integrate.

**Exchange and integration.** Put $a=a_z(\omega)$ and $B=B_z(\omega)$ at a label where both
orders are positive. Given $\eta>0$, set

$$
 \varepsilon=\min\left\{B/a,\frac{2\eta}{1+\lVert Y(z)\rVert^2}\right\}.
$$

In (4.9) the extra term is at most $\eta$.
Move the first flag from $Y(z)$ to $Y(z')$ by (4.7).
Since $\varepsilon a\le B$ and (7.7) is uniform in the order,
monotonicity of $\Delta_u$ gives

$$
 R_z(\omega)\le \eta+F_h(z')+o(1)+\Delta_u(B,Y(z),Y(z')).
$$

Letting $\eta$ decrease to zero gives

$$
 R_z(\omega)\le F_h(z\theta_\omega^{\,k-1})+o(1)
       +\Delta_u\bigl(B_z(\omega),Y(z),Y(z\theta_\omega^{\,k-1})\bigr).
\tag{7.8}
$$

Integrate over $Z_-\times\mathcal{P}_-$ with measure $dz\,d\mu$.
For each fixed label, right translation sends $Z_-$ into $Z_+$
and preserves Haar measure. Consequently

$$
 \int_{\mathcal{P}_-}\int_{Z_-} F_h(z\theta_\omega^{\,k-1})\,d z\,d\mu(\omega)
 \le \mu(\mathcal{P}_-)\int_{Z_+}F_h(z)\,d z=o(1)
$$

by (7.3) and boundedness of the label mass. For the last term, at each fixed $p$ enlarge the nonnegative integral to all $u$ above $p$ and to a full unit band containing $Z_-$. Both arguments use the same frame marking $\zeta\mapsto\kappa_0(\zeta) \mathsf m(b^*(\gamma(\zeta)))$, Fine by Lemma 5.3. For large $T$ every $p$ in this interval satisfies $I_p\subset H$. By (4.15) with $j=k-1$ the cost is at most $1/J$ before weighting. Its total contribution is at most

$$
\frac1J\sum_{|\log p-T|<\lambda}\frac{\log p}{p}=O_\lambda(1/J).
$$

Here the prime number theorem suffices. These estimates give an upper bound tending to zero for the integral in (7.8).

On the other hand, (6.3) gives

$$
\left|\int_{Z_-}\int_{\mathcal{P}_-}R_z(\omega)\,d\mu(\omega)\,d z
       -\frac{2\lambda}{m}\mu(\mathcal{P}_-)\right|
 \le\int_{Z_-}E(z)\,d z=o(1).
$$

Since $\lambda$ and $m$ are fixed, $\mu(\mathcal{P}_-)\to0$. Lemma 4.2 identifies this mass with (3.4).

∎

Together with Section 3 this proves Theorem 1.1. The only use of a positive lower bound on a set of labels was in the larger interval. No density statement on the smaller interval was assumed.

## 8. Change of field and the septic Jacobian

### 8.1 What a normal enlargement counts

Ordinarity and its failure are preserved by extension of the residue field at good places, since the $p$-rank is geometric. If $M/F$ is a fixed finite extension, then every exceptional place upstairs lies over an exceptional place downstairs. There are at most $[M:F]$ places above any one place and norms can only increase. In particular (1.1) passes to $M$.

For the counting identities alone, take any finite Galois extension $M/\mathbf{Q}$ containing $K$. Containment of $K^{\mathrm{conn}}$ is needed only when applying the preceding base-change argument to the main theorem. Let $D=[M:\mathbf{Q}]$, $a=[M:K]$ and let $\mathcal S$ consist of rational primes splitting completely in $M$. For $p\in\mathcal S$ outside the finite exclusions let $b_p$ be the number of nonordinary places of $K$ over $p$. Set $b_p=0$ at the excluded primes. Then

$$
\begin{aligned}
 \pi_M(x)&=D\,\#\{p\le x:p\in\mathcal S\}+O_M(\sqrt x+1),\\
 B_{A,M}(x)&=a\sum_{\substack{p\le x\\p\in\mathcal S}} b_p
                   +O_{A,M}(\sqrt x+1).
\end{aligned}\tag{8.1}
$$

Indeed, an unramified prime with a degree-one place in $M$ splits completely. Each of its $K$-places extends to $a$ places of $M$. Places of higher degree and the fixed finite exclusions account for the errors.

For clarity fix $w$ over such a split prime in $M$. The map $\sigma\mapsto\sigma^{-1}w$ bijects $\operatorname{Gal}(M/\mathbf{Q})$ with the places over $p$, since the decomposition group is trivial. The pullback of $w$ by $\sigma|_K$ is $(\sigma^{-1}w)|_K$. Each embedding occurs $a$ times among the automorphisms, and each $K$-place occurs $a$ times among the restrictions of the upstairs places. Hence the *distinct embeddings* $K\hookrightarrow M$ give each $K$-place exactly once. For the product over all these embeddings of the conjugates of $A$, the summand $a b_p$ in (8.1) becomes $D\mathbf 1_{\{b_p>0\}}$, by additivity of $p$-rank. The inequalities

$$
\mathbf 1_{\{b_p>0\}}\le b_p\le [K:\mathbf{Q}]\mathbf 1_{\{b_p>0\}}
$$

show that both density-one statements upstairs amount to having $o(x/\log x)$ split primes with any exceptional conjugate. These counts alone say nothing about degree-one places below nonsplit rational primes. That is why Lemma 4.2 was applied directly over $F$.

### 8.2 Proof for the septic

*Proof of Corollary 1.2.* The polynomial $P(x)=x^7-x-1$ has discriminant $6^6-7^7=-776887$. The smooth projective double cover has genus three and good reduction away from $2$ and the prime divisors of this discriminant, by separability of its branch divisor there. The Jacobian has good reduction at these good places.

Modulo $2$, the polynomial has no root in $\mathbf{F}_2$, $\mathbf{F}_4$ or $\mathbf{F}_8$. For nonzero elements of $\mathbf{F}_4$ we have $x^7=x$, and in $\mathbf{F}_8$ we have $x^7=1$ for $x\ne0$. Thus there is no factor of degree $1,2$ or $3$, and the septic is irreducible. Modulo $3$ one has

$$
P(x)=(x^2+x+2)(x^5+2x^4+2x^3+2x+1).
$$

The monic greatest common divisors with $x^{3^j}-x$ for $j=1,2,3$ are $1$, $x^2+x+2$ and $1$, respectively, so the two displayed factors are irreducible. Both characteristics are unramified for the polynomial. The Galois group contains a $7$-cycle and an element of type $(2,5)$, whose fifth power is a transposition. Conjugating this transposition by the cycle gives the edges of a connected graph on seven vertices, since each nonzero step modulo seven generates the cyclic group. The edge transpositions generate $S_7$.

Zarhin's theorem [Zar, Theorem 2.6(i)] now gives the full symplectic similitude Lie algebra on the rational Tate module. The algebraic monodromy group lies in $\operatorname{GSp}_6$ by the polarization, and its Lie algebra contains this full Lie algebra. Since $\operatorname{GSp}_6$ is connected, the algebraic group is $\operatorname{GSp}_6$. Thus $\mathbf{Q}^{\mathrm{conn}}=\mathbf{Q}$ for this Jacobian, and Theorem 1.1 applies.

∎

### 8.3 Why the field matters

For $E:y^2=x^3-x$ over $\mathbf{Q}$ and $p\equiv3\bmod4$, the terms at $x$ and $-x$ in the quadratic character sum cancel, giving trace zero. For $p\equiv1\bmod4$ the coefficient of $x^{p-1}$ in $(x^3-x)^{(p-1)/2}$ is

$$
(-1)^{(p-1)/4}\binom{(p-1)/2}{(p-1)/4}\not\equiv0\pmod p.
$$

It equals the trace modulo $p$ by Euler's criterion and the power sum formula over $\mathbf{F}_p$, since the polynomial has degree less than $2(p-1)$ and zero constant term. Lemma 2.1 and the prime number theorem in progressions give ordinary density $1/2$ over $\mathbf{Q}$, whereas (8.1) gives density one over $\mathbf{Q}(i)$. The nonidentity element of $\operatorname{Gal}(\mathbf{Q}(i)/\mathbf{Q})$ interchanges the two eigenspaces for the action of $\mathbf{Q}(i)$. Hence the trace vanishes on the entire open coset of $G_{\mathbf{Q}(i)}$ in $G_{\mathbf{Q}}$ lying over complex conjugation. It equals two at the identity, so the spanning assertion in Lemma 5.1 fails on this coset.

One can see the failure of Proposition 3.1 directly. Take $h=1$, $k=2$ and $0<\lambda\le 1/200$. Write $a_p$ for the trace. The first test $c_{1,1}=a_p/p$ is integral exactly at the inert odd primes. But $c_{1,2}=(a_p^2-2p)/p^2$ equals $-2/p$ there and has reduced denominator $p^2$ at every split odd prime. By partial summation in the two progressions, the mass in (3.3) tends to $\lambda$ and that in (3.4) tends to $2\lambda$.

## A. Concordance for the external estimates

The external inputs in Sections 4 and 5 are used by reference to [GLN]. The links below point to the fixed commit in that reference. Unqualified filenames in this appendix are under `GaussianModel/Foundations/SlidingFunctions`. Paths beginning with `../` start one level higher. Line numbers refer to this version. We give the construction and the specialized parameters to distinguish the results used here from other statements in the library.

### A.1 Existence and common parameters

Use `exists_ground` in [`Curves/Main`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Curves/Main.lean), lines 7–16. The supplied `Ground` includes the reading structure. In [`Curves/Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Curves/Defs.lean), lines 103–143, apply its extension condition to the initial cover itself, using reflexivity of the inclusion of fields. Take the resulting extension and the tower of that ground, with `HasCurves`. The instances in [`Averages/Main`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Averages/Main.lean), line 105, [`Values/Main`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Values/Main.lean), lines 6–16, and [`../Motives/Ramps/Main`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Motives/Ramps/Main.lean), line 147, give the averaging, comparison and response laws for these data. Obtain the digits and leading flag by `exists_lead` in [`Digits/Main`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Digits/Main.lean), lines 8–9. All the bands and gates of the argument are used in this same construction. Its existence has no hypothesis about $A$.

**Frobenius and measure.** The metric and real section are given in [`../Flow/Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Flow/Defs.lean), lines 7–22. For Input 4.1 the two files in `../Statement` are [`GaloisSystems`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Statement/GaloisSystems.lean), lines 7–15, and [`Coherence`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Statement/Coherence.lean), lines 59–75. The residue action is $x\mapsto x^p$. The tower law and `galois_inertia` are in [`Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Defs.lean), lines 104–119. See [`Averages/Weights`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Averages/Weights.lean), lines 111–130, for the weights and finite windows, [`Averages/Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Averages/Defs.lean), line 69, for `tendsto_total`, and [`../Flow/HaarVolume`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Flow/HaarVolume.lean), lines 68–70, for right invariance. The calculation of Galois coset masses can also be compared with [`Box/MainMarking`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Box/MainMarking.lean), lines 21–47.

**Averages.** For the law, joint law and metric see [`../Flag/Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Flag/Defs.lean), lines 8–59, and [`../Flag/JointLaw`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Flag/JointLaw.lean), lines 129–147. The notation $\mathcal A_z M$ means `T.avg M 0 z`. For `Marked`, `Loaded`, `total` and `resp` see [`Averages/Notation`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Averages/Notation.lean), lines 10–14 and 50–61. The underlying average is defined by choice in [`../Motives/Averages/Definition`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Motives/Averages/Definition.lean), lines 10–26. We need its properties only on bounded measurable marks with finite nonnegative prime weights and positive scale. [`Averages/Existence`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Averages/Existence.lean), lines 104–116, gives the requisite existence and identification on this domain. For each fixed $z$ the position support leaves finitely many primes. The scale here is $e^{t(z)}$.

Input 4.3 uses [`Averages/Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Averages/Defs.lean), lines 24–50 and 67–68. The upper endpoint in `avg_rise` gives (4.5). For the disjoint-site identity see [`TensorFactors`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Motives/FlagGeometry/TensorFactors.lean) in `../Motives/FlagGeometry`, lines 7–16, as used in [`Levels/Main`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Levels/Main.lean), lines 139–142. Measurability and the height bound follow from [`Averages/Bounded`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Averages/Bounded.lean), lines 9–17 and 90–109, and [`Averages/Basic`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Averages/Basic.lean), lines 12–24.

**Orders and exchange.** In `../Motives/Ramps` the file [`DistancePairing`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Motives/Ramps/DistancePairing.lean), lines 9–15, defines the local distance and response. For Input 4.4 use [`Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Motives/Ramps/Defs.lean) in the same directory, lines 9–21 and 41–64. Our $\Delta$ denotes `rampDist`. By the definition in [`../Motives/GaloisMarks/Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Motives/GaloisMarks/Defs.lean), line 15, the two orders are

$$
a_z(\omega)=D.\mathrm{thick}(1,t(z)-\log p,\omega),\qquad
 B_z(\omega)=D.\mathrm{thick}(J^{-C_1},t(z),\omega),
$$

where $D$ here denotes the tower's prime divisors. Positivity on the window is the almost-everywhere assertion in [`../Motives/Averages/Marks`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Motives/Averages/Marks.lean), lines 79–86. The two orders must be evaluated at the indicated different positions.

### A.2 Digit estimates and uniformity

**Readings and controls.** For Input 4.5 use [`../Statement/Coherence`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Statement/Coherence.lean), lines 13–54, and [`../Motives/Readings/Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Motives/Readings/Defs.lean), lines 70–85. Apply `Lead.on` to the actual coordinate support. The flag action preserves size and commutes with scaling by [`Symmetry`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Motives/FlagGeometry/Symmetry.lean), lines 12–26, in `../Motives/FlagGeometry`. The normalized residues and gates are given in [`Digits/Gates`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Digits/Gates.lean), lines 68–82, 120 and 144, and [`Digits/Marks`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Digits/Marks.lean), lines 29–65 and 72–110. The finite-list estimate is `d2_flag_le_of_list` in [`Digits/Carries`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Digits/Carries.lean), lines 52–57, with both precisions $N$ and exceptional probability zero. For (4.10), apply [`Digits/Scrambling/Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Digits/Scrambling/Defs.lean), lines 20 and 29–43, then [`Digits/Scrambling/Criteria`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Digits/Scrambling/Criteria.lean), lines 27–35, and [`Digits/Scrambling/Main`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Digits/Scrambling/Main.lean), lines 58–66, with initial shift zero.

**Bessel inequalities.** Input 4.6 uses [`Digits/Staircase`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Digits/Staircase.lean), lines 123–125, with empty auxiliary set. Independence over $\mathbf{Q}_\ell$ implies the required independence over $\mathbf{Z}_\ell$. Use [`Averages/Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Averages/Defs.lean), lines 53–56 for `avg_bessel`, and lines 13–17 for `AnyLoads.bessel`. In the latter application the finite loads have order $e^{t(z)}(\log p)/p$ times the prime divisor order. The height term is divided by $e^{t(z)}$.

**Comparison estimates.** For Input 4.7, use [`Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Defs.lean), lines 10–11 and 69–74, and [`Values/Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Values/Defs.lean), lines 9–17 and 27–29. The estimate (4.15) uses `Values.thin` at exponent one, with average parameter zero and translation exponent $k-1$ in the application. Its proof is in [`Values/Crossing/Main`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Values/Crossing/Main.lean), lines 111–134. The threshold precedes the choice of subgroup, marking, band, prime and translation exponent. For the genus bound see [`../Motives/Arithmetic/Main`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Motives/Arithmetic/Main.lean), lines 15–20.

**The untwisted estimate.** For Input 5.4, take the coefficient structure of [`Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Defs.lean), lines 14–23, with type index set of size one. Lines 77–101 and 135 there specify the strength, the position threshold and `MostlyIntegral`. See also [`../Integers/PrimeIntervals`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Integers/PrimeIntervals.lean), lines 77–88. Use [`Levels/Defs`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Levels/Defs.lean), lines 13–15, and `weakBound` in [`Levels/Main`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Levels/Main.lean), lines 278–288. No integrality of the twisted coefficient is assumed in this input.

**Normalizations and uniformity.** For Haar measure see [`../Flow/HaarVolume`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Flow/HaarVolume.lean), lines 23–45. The probability measure above a prime is in [`../Integers/PrimeIntervals`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Integers/PrimeIntervals.lean), lines 37–39. For the normal inertia subgroup and the Frobenius class modulo inertia, see [`../Motives/Arithmetic/GaloisFrobenius`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Motives/Arithmetic/GaloisFrobenius.lean), lines 118–162. The uniform control readings come from [`../Motives/Digit/Variables`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Motives/Digit/Variables.lean), lines 92–110, and [`Digits/Variables`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Digits/Variables.lean), lines 125–128. The coefficient and gate identities are in [`Digits/Gates`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Digits/Gates.lean), lines 82–91 and 193–199. For the common comparison number in the norm estimate see [`Values/Models/Norm`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/SlidingFunctions/Values/Models/Norm.lean), lines 76–92. The decay condition `Tiny` is defined in [`../Motives/GaloisMarks/Asymptotics`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/Motives/GaloisMarks/Asymptotics.lean), line 8.

### A.3 Scope of the external checks

The public verification files of Sutherland [Sut] concern a specified collection of results in [GLN]. The verification reported here is a separate check of the two declarations in Appendix B. It uses the imported theorems at the pinned revision and follows their axiom dependencies through the application.

## B. The formal theorem and its proof

**Statement.** The file [Statement.lean](formal/Statement.lean) formulates the theorem for a smooth proper commutative group scheme of relative dimension $g>0$ with geometrically connected fibres over a number field. Good reduction at $v$ requires an abelian model over the local ring and an isomorphism of its generic fibre with the given base change as a group scheme. Ordinarity is the assertion that the geometric special fibre has exactly $p^g$ points killed by $p$. The count runs over all nonzero prime ideals, including places of higher residue degree.

**One field.** The coordinates identify the $101^n$-torsion at every level, compatibly with addition and multiplication by $101$. Both a matrix and its inverse enter the coordinates for the Zariski closure over an algebraic closure of $\mathbf{Q}_{101}$. This realizes the general linear group as a closed subvariety of affine space. The pointwise stabilizer of the embedded field must equal the preimage of the identity component. The lemma `field_independent` proves equality of the embedded fields for any two compatible bases. The extension precedes the limit over real cutoffs in the formal statement.

**Arithmetic and geometry.** The file [`GeometricTheorems.lean`](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Results/Clauses/AbelianVarieties/Assembly/GeometricTheorems.lean), lines 23–45, in [GLN] assembles the geometric facts needed here. In [Proof.lean](formal/Proof.lean) we use them to derive the characteristic polynomial, Weil bound and specialization statements in the lemma `geometric_direct`. The prime ideal theorem supplies the total count. The Dirichlet limit is taken from the right at one, with denominator the sum over all prime ideals. The lemma `logarithm_iff` also proves equivalence with division by $\log(1/(s-1))$.

**Comparison.** The two derivations make different choices in Sections 5–7. Here we combine the exterior characters in one direct sum. In Lean we fix $h$ first and extend one exterior character by zero. Its translates give a frame across the cosets. The auxiliary tests supplement the selected labels in the identity block by labels in the other blocks, where the gate reading vanishes. The comparison uses the same marking in both intervals. In particular, the indicator of the varying set of primes never enters the marking in `Values.thin`.

The formal proof uses $N=\lfloor T/(2\log 101)\rfloor$, $n=(3k(2g+h+1)+10)N$ and $J=n^2$. It bounds the integral on the full band before restricting the labels. It then selects a point in the band at which the sum of the errors is small. Section 7 instead keeps the band integral to the end. The band has fixed positive measure, which accounts for the factor $2\lambda/m$ in the last display of that section.

**Scope.** In the namespace `OrdinaryGeometry`, the theorem `connectedOrdinaryReduction` proves Theorem 1.1 at $101$. The second theorem, `potentialOrdinaryReduction`, asserts the existence of a suitable finite extension without imposing the connected-field condition. Both declarations use only propositional extensionality, classical choice and the quotient axiom. Serre's theorem on independence of the auxiliary prime and the separate calculation of monodromy in Corollary 1.2 lie outside these declarations.

## Acknowledgments

The author used OpenAI's Codex to develop the argument, check the sources, perform finite calculations, formalize the theorem in Lean and prepare the manuscript. Five AI reviewers examined the earlier draft. A separate AI review compared the formal statement with the intended theorem. Human peer review remains open. The author thanks the developers of [GLN] and acknowledges Andrew V. Sutherland's documentation of the verification of that library.

## References

**[CLMPT]** V. Cantoral Farfán, W. Li, E. Mantovan, R. Pries and Y. Tang, *Positive density of primes of ordinary reduction for abelian varieties of simple signature*, preprint, [arXiv:2508.11174](https://arxiv.org/abs/2508.11174). [Author's copy](https://math.berkeley.edu/~ytang/muord.pdf).

**[GLN]** `constantterm`, *gln*, Lean source repository, [GaussianModel, Foundations](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations), commit `2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474`. Individual source files are linked in Appendix A.

**[Mil]** J. S. Milne, *Abelian varieties*, in G. Cornell and J. H. Silverman (eds.), *Arithmetic Geometry*, Springer, 1986, 103–150. [Corrected text](https://www.jmilne.org/math/xnotes/AVs.pdf), January 2, 2022.

**[Pin]** R. Pink, *$\ell$-adic algebraic monodromy groups, cocharacters, and the Mumford–Tate conjecture*, J. Reine Angew. Math. **495** (1998), 187–237. [Author's version](https://people.math.ethz.ch/~pink/ftp/AMT-v3.pdf).

**[Sut]** A. V. Sutherland, [*Verification files for Lean proofs of Langlands reciprocity for $\mathrm{GL}_n$ and related results*](https://math.mit.edu/~drew/gln/), MIT, update of December 30, 2026.

**[Zar]** Y. G. Zarhin, *Very simple $2$-adic representations and hyperelliptic Jacobians*, [arXiv:math/0109014v2](https://arxiv.org/abs/math/0109014v2), 2001.
