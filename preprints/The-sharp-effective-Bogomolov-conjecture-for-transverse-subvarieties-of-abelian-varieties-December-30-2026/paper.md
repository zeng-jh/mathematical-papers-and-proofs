# The sharp effective Bogomolov conjecture for transverse subvarieties of abelian varieties

Jinhong Zeng<br>
AI-generated preprint<br>
December 30, 2026

**Abstract.** We present a proof of the sharp effective Bogomolov conjecture in its degree formulation for transverse subvarieties of abelian varieties over number fields. Let $V$ have positive dimension $n$ and codimension $r>0$ in a polarized abelian variety $(A,L)$ of dimension $g$. We obtain $\mu_L(V)\ge c_{g,n}(\deg_L A/\deg_L V)^{1/r}$ with an explicit positive constant depending only on $g$ and $n$. The exponent is optimal and there is no logarithmic loss. The proof pairs the slopes of the conormal bundle with the eigenvalues of an average tangent projection. This determines a polarization and a test function for the arithmetic Hodge index theorem. We give explicit bounds for curves on abelian surfaces and on elliptic squares.

## 1. Introduction

For a transverse curve on an abelian surface, the sharp effective Bogomolov conjecture predicts a uniform positive lower bound for the product of its essential minimum and its degree. In codimension $r$ the predicted power of the degree is $1/r$. We prove this bound and retain the ambient degree, so that the resulting constant depends only on the dimensions.

Let $A$ be an abelian variety of dimension $g$ over a number field $K$ and $L$ a symmetric ample line bundle. For an integral closed subvariety $V\subset A_{\overline K}$ of dimension $n$ and codimension $r=g-n$, set $d=\deg_L V=c_1(L)^n\cdot[V]$ and $\lambda=\deg_L A=c_1(L)^g\cdot[A]$. We use the absolute Néron–Tate height $\widehat h_L$ and write
$$
 \mu_L(V)=\inf\{s\in\mathbf R:\{x\in V(\overline K):\widehat h_L(x)\le s\}
                              \text{ is Zariski dense in }V\}.
$$
We call $V$ transverse if it lies in no translate of a proper abelian subvariety by a geometric point.

**Theorem 1.1 (sharp effective Bogomolov bound).** Let $1\le n<g$ and let $V$ be transverse. Put
$$
 C=(g/n)^n,\qquad K_0=(2^g C^{r+1})^{1/r},\qquad
 \eta=\frac1{3C},\qquad a_m=\binom m2,\quad m=2n.
$$
Then
$$
 \boxed{\displaystyle \mu_L(V)\ge
 c_{g,n}\left(\frac{\lambda}{d}\right)^{1/r}},
 \qquad
 c_{g,n}=\frac{\eta^4}{24(m+1)g^6 a_m^2 K_0}.
 \tag{1.1}
$$

The estimate applies to singular subvarieties and imposes no condition on the size of the translation stabilizer. Replacing $L$ by $qL$ for a positive integer $q$ multiplies both sides by $q$.

**Corollary 1.2 (the fixed-polarization conjecture).** For every fixed $(A,L)$ of dimension $g\ge 2$, all positive-dimensional proper transverse integral $V\subset A_{\overline K}$ satisfy
$$
 \mu_L(V)(\deg_L V)^{1/\operatorname{codim}_A V}\ge c(A,L)>0,
 \qquad
 c(A,L)=\min_{1\le j<g}c_{g,j}\lambda^{1/(g-j)}.
 \tag{1.2}
$$

**Proof.** Multiply (1.1) by $d^{1/r}$ and take the minimum over the possible dimensions. The resulting constant is independent of the field of definition and equations of $V$. $\square$

### Origins and consequences

The qualitative Bogomolov theorem of Ullmo [Ullmo] and Zhang [Zhang] implies $\mu_L(V)>0$ for each such $V$. The issue in (1.2) is how that positive number varies with $V$. For example, a bound of the form $\mu_L(V)\ge c(A,L,\varepsilon)d^{-1/r-\varepsilon}$ for every $\varepsilon>0$ allows the constant to deteriorate as $\varepsilon$ decreases. The formulation with this loss appears in Checcoli, Veneziano and Viada [CVV, Section 1].

Galateau [Galateau, Theorem 1.1] obtains a bound with a logarithmic loss under a positive-density hypothesis on ordinary reduction. Goel [Goel, Theorem 1] reports an obstruction-index bound for general abelian varieties. In the transverse case its degree consequence has the form
$$
 \mu_L(V)\ge c\left(\frac{\lambda}{d}\right)^{1/r}
                      \bigl(\log(3+\lambda+d)\bigr)^{-\kappa},
 \qquad c,\kappa>0,
$$
with constants depending on the polarized ambient variety. The logarithmic factor tends to zero as $d$ grows. Equation (1.1) removes that loss from the degree bound and gives an explicit dimension-only constant after the normalization by $\lambda$. A bound in terms of an obstruction index can contain more information when $V$ lies on a low-degree hypersurface. We address the degree formulation here.

**Proposition 1.3 (optimality of the exponent).** Fix $(A,L)$ and a transverse $V$ as in Theorem 1.1. For each $0\le\beta<1/r$, the infimum of $\mu_L(W)(\deg_L W)^\beta$ over transverse integral $W$ of codimension $r$ in $A_{\overline K}$ is zero.

**Proof.** For an integer $q\ge2$ choose any irreducible component $W_q$ of $[q]^{-1}V$. Multiplication by $q$ is finite étale in characteristic zero, so every component maps onto $V$ and has dimension $n$. Containment of $W_q$ in a proper translate would give the same containment for $V$ after applying $[q]$. Thus $W_q$ is transverse.

A finite surjection of integral varieties takes dense point sets to dense sets, and inverse images of dense point sets are dense. For the latter assertion the image of the complement of any nonempty open set is closed of smaller dimension. Since $\widehat h_L([q]x)=q^2\widehat h_L(x)$, it follows that $\mu_L(W_q)=q^{-2}\mu_L(V)$. By the projection formula and $[q]^*L\equiv q^2 L$,
$$
 q^{2n}\deg_L([q]^{-1}V)=q^{2g}d.
$$
In particular $\deg_L W_q\le q^{2r}d$. Consequently
$$
 0\le\mu_L(W_q)(\deg_L W_q)^\beta
 \le \mu_L(V)d^\beta q^{2r\beta-2}\longrightarrow0 .
$$
This argument uses no irreducibility assumption on the full inverse image. $\square$

### The method and its antecedents

The proof brings together two inequalities. The first is a geometric estimate for sections vanishing to high order along $V$. We use restriction to a complete intersection curve and semistability there to obtain a product of conormal slopes. The second is the arithmetic Hodge index inequality of Yuan and Zhang [YZ1]. A vertical change of metric turns that inequality into a quadratic whose linear coefficient measures correlation between two projections. The fundamental inequality [YZ2] controls its constant term by the essential minimum.

The difficulty is that a tangent plane may almost always miss a given direction. A test based on a single conormal line can then have very small correlation. The product estimate allows the rank of the conormal space used in the test to depend on the tangent distribution. Changing the polarization at the same time compensates for the cost in the height.

### Proof overview

**1. Average the tangent planes.** Section 2 identifies the mean tangent projection $B$ with a rational Rosati-symmetric endomorphism. The polarization with matrix $B^{-1}$ has volume $\lambda/\det B$, whereas its degree on $V$ is at most $Cd$.

**2. Match a slope to an eigenvalue.** Sections 3 and 4 use the determinant to compare the product of the conormal slopes with the product of the smallest eigenvalues of $B$. A step of rank $\ell$ in the Harder–Narasimhan filtration gives an eigenvalue scale $b$ and a polarization $N$ with $\mu_N(V)\le 2\mu_L(V)/b$.

**3. Construct a test function.** On the square of a resolution, Section 5 centers the conormal projection and pairs two independent copies. The covariance has a uniform lower bound, while the energy is at most $2g\ell K_0Db$, where $D=(d/\lambda)^{1/r}$.

**4. Cancel the scale.** Section 6 averages the inequalities obtained from the sum and difference maps. The discriminant bounds the square of the covariance term by a constant times $\mu_N(V)Db$. The factors $b$ and $1/b$ cancel. Section 7 specializes the result to curves on abelian surfaces and elliptic squares.

### Conventions

After a finite extension we may assume that all algebraic data in use are defined over the same number field. We use additive notation for rational line bundles. A rational numerical divisor class on an abelian variety has a unique symmetric lift in $\operatorname{Pic}(A)_{\mathbf Q}$, obtained by averaging with inversion, which acts by $-1$ on $\operatorname{Pic}^0$. A bar denotes a canonical adelic metric or the indicated induced metric. We normalize arithmetic intersections by the field degree. Infinite-place averages count every embedding with weight $1/[K:\mathbf Q]$. We take $d^c=(i/2\pi)(\bar\partial-\partial)$.

Resolve the closure of the graph of the tangent Gauss map in characteristic zero. We get a smooth projective $X$ and a birational map to $V$, with composite $j:X\to A$. Over the immersed locus, translation to the origin identifies the tangent planes with subspaces of $\operatorname{Lie}(A)$. The graph supplies a rank $n$ plane bundle everywhere on $X$. Its annihilator $E$ is a rank $r$ subbundle of the trivial cotangent bundle with fiber $\operatorname{Lie}(A)^\vee$. These extensions will also be used after further resolutions. For any polarization $H$, its pullback to $X$ is big and nef. Write $d_H=H^n\cdot V$.

## 2. A polarization from the average tangent plane

At a complex embedding let $P_x$ denote orthogonal projection onto the extended tangent plane in the metric of $L$, and set $\omega_L=j^*c_1(\bar L)$. Define

$$
 B=\frac1d\int_X P_x\,\omega_L^n .
$$

**Lemma 2.1.** The average $B$ has trace $n$ and satisfies $0<B\le I$. It comes from a rational Rosati-symmetric endomorphism, and its eigenvalues are independent of the embedding.

**Proof.** The trace and the weak inequalities follow pointwise. A kernel vector would yield a nonzero invariant covector vanishing on all general tangent planes. The sums of copies of $V-V$ form an increasing sequence of irreducible closed sets. When their dimensions stabilize, the stable set is closed under addition and inversion, hence is the abelian subvariety generated by $V-V$. Transversality makes it all of $A$. Generic smoothness of a dominant sum of differences then rules out such a covector.

On $W=H_1(A(\mathbf C),\mathbf Q)$ write $\Omega$ for the alternating form of the polarization. For an invariant real covector $\beta$ and $u\in W_{\mathbf R}$ we have

$$
 \beta(Bu)=-\frac nd\int_V(\iota_u\Omega)\wedge\beta\wedge\Omega^{n-1}.
 \tag{2.1}
$$

On a complex tangent plane the first factor restricts to contraction by $P_xu$. Contracting the vanishing form $\beta\wedge\Omega^n$ on this plane proves (2.1), including its sign. Rational inputs give rational periods. The rational linear map $B$ commutes with the complex structure. Clearing denominators and applying the algebraization of complex torus homomorphisms gives a rational endomorphism of $A$. It descends to the algebraic closure of the number field by invariance of homomorphisms under algebraically closed extension [Milne, Conrad]. Self-adjointness gives Rosati symmetry.

Identify symmetric rational endomorphisms with rational divisor classes relative to $L$ [Moonen]. Write $H_W$ for the Hermitian matrix of such a class $W$ in $L$-unitary coordinates. Indeed, for a self-adjoint $h$ with $ah$ integral, the class

$$
 \frac{(ah+1)^*L-(ah-1)^*L}{4a}
$$

has matrix $h$. Positive definite matrices give ample classes by the Riemann form criterion, and semidefinite ones give nef classes by approximation.

At each embedding, restriction of the invariant form for $W$ gives

$$
 \operatorname{tr}(BH_W)=\frac{n\,W\cdot L^{n-1}\cdot V}{d}.
$$

For two classes $Z,W$, expansion of $\det(I+xH_Z+yH_W)=(L+xZ+yW)^g/\lambda$ gives

$$
 \operatorname{tr}(H_Z H_W)
 =\frac{g^2(Z\cdot L^{g-1})(W\cdot L^{g-1})}{\lambda^2}
 -\frac{g(g-1)Z\cdot W\cdot L^{g-2}}{\lambda}.
$$

The class representing the first average therefore has the required trace pairings at every embedding. Since each average is itself represented by a rational class, pairing the difference with itself proves equality. For that class $W_B$ the characteristic polynomial is $(zL-W_B)^g/\lambda$, independently of the embedding. $\square$

Order the eigenvalues $1\ge b_1\ge\cdots\ge b_g>0$. Let $T$ be the rational polarization with matrix $B^{-1}$. Then $T\ge L$ in nef order, $T^g=\lambda/\det B$, and the trace identity gives $T\cdot L^{n-1}\cdot V=gd/n$. By log concavity of mixed nef intersections on $X$,

$$
 d\le d_T\le \frac{(T\cdot L^{n-1}\cdot V)^n}{d^{n-1}}=Cd .
 \tag{2.2}
$$

Thus small eigenvalues can increase the ambient volume without a comparable increase in the degree of $V$.

## 3. A product bound for conormal slopes

Fix an ample class $A_X$ and choose a small rational $\epsilon>0$ such that $J=T+\epsilon A_X$ on $X$ satisfies

$$
 a=T\cdot J^{n-1}\le 2d_T,\qquad d'=J^n\ge d_T .
$$

Write the Harder–Narasimhan slopes of $E$ for $J^{n-1}$, repeated with their ranks, as $-e_1\ge\cdots\ge-e_r$. Every $e_i$ is positive. Indeed, the first saturated step is generically a subbundle of a trivial bundle, so its degree is nonpositive. If its degree were zero, a nonzero Plücker coordinate would give a section of the dual determinant with effective divisor of degree zero. Ampleness forces that divisor to vanish. All the coordinate ratios would be regular functions on projective $X$ and hence constant. This gives a constant nonzero conormal subspace, contradicting Lemma 2.1. Here determinants are reflexive determinants on smooth $X$, and the coordinates extend across the codimension two exceptional set of a saturated inclusion.

**Proposition 3.1.** With these choices,

$$
 T^g\prod_{i=1}^{r}e_i\le \frac{a^g}{(d')^{n-1}} .
 \tag{3.1}
$$

**Proof. Step 1. Symbols along the subvariety.** For large divisible $k$, filter $H^0(A,kT)$ by vanishing order at the generic point of $V$. Krull intersection and finite dimensionality give a finite separated filtration. Its order $h$ quotient injects into

$$
 H^0\bigl(X,j^*(kT)\otimes\operatorname{Sym}^h E\bigr).
 \tag{3.2}
$$

To see regularity at the exceptional points, express a section locally as $p$ times a frame. Evaluate its order $h$ term on an invariant tangent vector $w$ by pulling back $D_w^h p/h!$ times that frame. Lower derivatives vanish on a dense smooth locus and hence everywhere after pullback. This removes the lower terms from a change of frame. In regular local coordinates on the smooth locus the symbol is a polynomial on normal vectors, with kernel given by the next vanishing order. The extended ambient symbol lies in the symmetric conormal subbundle everywhere by closedness. This proves (3.2) without a smoothness hypothesis on $V$.

**Step 2. Restriction to one curve.** Cut $X$ by general members of $|m_i J|$, $1\le i<n$, with the $m_i$ sufficiently large and divisible. Choose a smooth complete intersection curve $Z$ avoiding the loci of failure of local freeness of the filtration and its quotients. The Mehta–Ramanathan restriction theorem, in the form of [Graf, Theorem 1.1] with empty prescribed set, allows the finitely many semistable quotients to remain semistable on this same curve. One may take equal sufficiently divisible degrees. The choices are independent of $h$ and $k$. Passing to $\mathbf C$ preserves the dimensions of sections and the semistability conditions. Indeed a destabilizing quotient with a fixed Hilbert polynomial would give a point of the corresponding Quot scheme over the original algebraically closed field.

Put $M=\prod_i m_i$. The restricted quotient slopes are $-M e_i$. For $n=1$ take $Z=X$ and $M=1$. Otherwise filter the sections in (3.2) by powers of the ideal of $Z$. This filtration again terminates by Krull intersection. The order $q$ term injects into sections of the restricted bundle tensored with

$$
 \operatorname{Sym}^{q}\!\left(\bigoplus_{i=1}^{n-1}
                      \mathcal O_Z(-m_iJ)\right).
$$

This follows from the associated graded description of a regular immersion. Thus a monomial indexed by $u\in\mathbf Z_{\ge0}^{n-1}$ contributes a twist by $-\sum_i m_i u_i J$. For $n=1$ there is just one empty index.

**Step 3. Counting sections.** On $Z$ the induced filtration of a symmetric power has graded pieces that are tensor products of symmetric powers of the quotient bundles. These are semistable in characteristic zero [Lazarsfeld, Corollary 6.4.14]. A rank $w$ block of slope $z$ contributes rank $\binom{p+w-1}{w-1}$ and slope $pz$ in degree $p$. Tensor slopes add. For a semistable bundle of rank $w$ and slope $z$ we have $h^0\le w(1+z)_+$, where $s_+=\max(0,s)$. For negative slope there are no sections. Otherwise evaluation at $\lfloor z\rfloor+1$ distinct points is injective, since the twisted slope becomes negative.

The ranks just computed count monomials in the $r$ individual slots, including distinct slots of equal slope. Summing over the two orders and these slots gives

$$
 h^0(A,kT)\le
 \sum_{\alpha\in\mathbf Z_{\ge0}^{r},\,u\in\mathbf Z_{\ge0}^{n-1}}
 \left[1+M\left(ka-e\cdot\alpha-d'\sum_i m_i u_i\right)\right]_+ .
 \tag{3.3}
$$

There are $g-1$ indices. Divide by $k^g$ and rescale each index by $k$. Positivity of every cost places the support in a fixed compact simplex. The additive $1$ makes a contribution tending to zero. Changing variables in the limiting integral by the costs gives

$$
 \frac{M}{(\prod_i e_i)(d')^{n-1}\prod_i m_i}
 \int_{\mathbf R_{\ge0}^{g-1}}\left(a-\sum_i z_i\right)_+\,dz
 =\frac{a^g}{g!(d')^{n-1}\prod_i e_i}.
$$

The leading term on the left of (3.3) is $T^g/g!$ after division, by Riemann–Roch. This proves (3.1). $\square$

Combining (2.2) and (3.1), and retaining the ambient volume, gives

$$
 \begin{aligned}
 \prod_i e_i
 &\le \frac{2^g d_T^{r+1}\det B}{\lambda}\\
 &\le (K_0 D d)^r\prod_{i=1}^r b_{g-i+1}.
 \end{aligned}
 \tag{3.4}
$$

The second line uses $b_i\le1$. In particular (3.4) retains the contribution of the smallest eigenvalues.

## 4. Choosing a rank and a polarization together

**Lemma 4.1.** There is a rank $\ell$ conormal subbundle $S$ on a further resolution, with $1\le\ell\le r$, a rational polarization $N$ on $A$ and a number $b>0$ with the following properties. Put $G=\det S^\vee$ and $v=d_N$. Then

$$
 d\le v\le Cd,\qquad \mu_N(V)\le\frac{2}{b}\mu_L(V),\qquad
 \frac{G\cdot N^{n-1}}v\le \ell K_0 D b .
 \tag{4.1}
$$

In the metric of $N$ let $P_x$ denote the tangent projection and $Q_x$ the orthogonal projection onto the metric dual of $S_x$. At each embedding, with expectation for the probability measure $\omega_N^n/v$, put $B_N=\mathbf E P$ and $A_N=\mathbf E Q$. Then

$$
 \operatorname{tr}(B_N A_N)\ge\eta .
 \tag{4.2}
$$

**Proof.** By (3.4) at least one $i$ satisfies $e_i\le K_0 Dd\,b_{g-i+1}$. Move to the end $\ell$ of its block of equal slopes. The eigenvalue on the right can only increase. Set $b=b_{g-\ell+1}$. Resolve the rational Grassmannian map given by this step of the filtration and pull back the universal subbundle to obtain $S\subset E$. Its Plücker bundle $G$ is nef. Saturation gives a subbundle outside codimension at least two on the original $X$, so its determinant pushes forward to the original determinant class. By the projection formula with $J$ pulled back,

$$
 G\cdot J^{n-1}=\sum_{i\le\ell}e_i\le\ell K_0 Dd\,b .
$$

Choose a rational $t$ with $b\le t\le 2b$ and take $N$ with matrix $H=(1+t)(B+tI)^{-1}$. It is a rational class by Lemma 2.1. The eigenvalue inequalities give

$$
 I\le H\le B^{-1},\qquad H\le (1+1/t)I\le (2/b)I .
$$

Hence $L\le N\le T$ in nef order. Monotonicity of mixed nef intersections proves the degree and Plücker bounds in (4.1). The last matrix inequality gives the pointwise height comparison by nonnegativity of the canonical heights for nef symmetric classes. For real coefficients this follows by continuity from rational ample approximations. Passing to dense height thresholds gives the bound on $\mu_N$.

Use $H^{1/2}$ to pass from $L$-unitary to $N$-unitary coordinates. At each embedding,

$$
 B_N\succeq\frac d v H^{1/2} B H^{1/2}.
 \tag{4.3}
$$

Indeed the quadratic form on $w$ on the left is $n/v$ times the integral of the invariant form with $N$-matrix $ww^*$ against $\omega_N^{n-1}$. Replacing that power by $\omega_L^{n-1}$ decreases the integral weakly. The same test form has $L$-matrix $H^{1/2}ww^*H^{1/2}$, giving the right side. This calculation works for every complex vector $w$.

On the first $g-\ell+1$ eigenvectors of $B$ the right side of (4.3) has eigenvalues at least $(1/C)b/(b+t)\ge\eta$. The complementary space has dimension $\ell-1$. Since $0\le A_N\le I$ and $\operatorname{tr}A_N=\ell$, at least one unit of its trace lies on the first space. This proves (4.2). The choices of $N$ and $S$ are common to all embeddings. $\square$

## 5. A test function on the square

On $Y=X\times X$ put $U=N_1+N_2$, where subscripts denote pullbacks via the two factors, and set $Z=U^m=\binom{2n}{n}v^2$. The probability measure $c_1(\bar U)^m/Z$ is the product measure from Lemma 4.1. In this section we work at a fixed embedding. Define

$$
 \begin{aligned}
 f(x,y)&=\operatorname{tr}\big((Q_x-A_N)(Q_y-A_N)\big),\\
 k(x,y)&=\operatorname{tr}(P_xP_y).
 \end{aligned}
$$

The functions are real and smooth on $Y$. Conjugate embeddings give conjugate data and the same real values after conjugation. Centering gives $\mathbf E f=0$.

**Lemma 5.1 (covariance and energy).** One has

$$
 \mathbf E(fk)\ge\frac{\eta^2}{g^2},
 \qquad
 \frac1Z\int_Y df\wedge d^c f\wedge c_1(\bar U)^{m-1}
 \le 2g\ell K_0Db .
 \tag{5.1}
$$

**Proof.** View the Hermitian matrices as a real Euclidean space of dimension $g^2$ with inner product $\operatorname{tr}(H_1H_2)$. Regard the tensor

$$
 \mathcal C=\mathbf E\big[(Q-A_N)\otimes(P-B_N)\big]
$$

as an operator on this space. Expanding in an orthonormal basis and using independence of $x$ and $y$ gives $\mathbf E(fk)=\|\mathcal C\|_{\mathrm{HS}}^2$. At each point $P_xQ_x=0$, so $\operatorname{tr}\mathcal C=-\operatorname{tr}(A_NB_N)$. Cauchy–Schwarz against the identity and (4.2) give the first assertion.

For the energy estimate let $\gamma$ be the pullback of the Fubini–Study form by the Plücker morphism defining $G$, normalized to have mass one on a line. With $y$ fixed we claim

$$
 (i/\pi)\partial_x f\wedge\bar\partial_x f\le 2g\gamma_x.
$$

Take a unitary Grassmannian chart given by graphs of matrices $z$ with the given point at $z=0$. The Plücker form is $(i/2\pi)\partial\bar\partial\log\det(I+z^*z)$. At zero the differential of the orthogonal projection has off-diagonal blocks $dz,dz^*$. Hence the squared norm of the holomorphic differential of its pairing with $Q_y-A_N$ is bounded by the squared Frobenius norm of one block of that matrix. This is at most $g$, since $-I\le Q_y-A_N\le I$. Metric duality exchanges the blocks and gives the same estimate for the conormal plane. Pulling back proves the claim.

The estimate also holds in the other variable. Cross terms integrate to zero by bidegree on each factor. Each pure term contributes the combinatorial factor $\binom{2n-1}{n-1}/\binom{2n}{n}=1/2$. Consequently the normalized energy is at most $2g(G\cdot N^{n-1})/v$. Apply (4.1). $\square$

## 6. The arithmetic Hodge index argument

We work over a common number field and use the normalization of Section 1. Let $j_i:Y\to A$ denote the maps through the two projections and set

$$
 D_\pm=(j_1\pm j_2)^*N,\qquad
 R=\tfrac12(D_+-D_-).
$$

The parallelogram identity gives $\bar D_\pm=\bar U\pm\bar R$. This holds with the canonical metrics by rigidified cubical identities on $A^2$ and uniqueness for doubling, followed by pullback. The classes $\bar D_\pm$ and $\bar U$ are nef adelic classes [YZ2, Section 6.1]. At infinity the canonical curvature is invariant. Indeed a metric with invariant curvature has constant discrepancy under rigidified doubling, and normalization at zero removes that constant.

### Pointwise primitivity and its correction

Temporarily use letters for curvature forms. At a pair of immersed points take orthonormal frames for the two tangent planes in the metric of $N$. The matrix for $U+zR$ has identity diagonal blocks and off-diagonal blocks $zC_{xy},zC_{xy}^*$, where $C_{xy}$ is the mixed Gram matrix. Its determinant relative to $U$ is $\det(I-z^2 C_{xy}^*C_{xy})$. The coefficient of $z^2$ is $-\operatorname{tr}(P_xP_y)$. Comparing powers gives

$$
 RU^{m-1}=0,\qquad R^2 U^{m-2}=-\frac{k}{a_m} U^m .
 \tag{6.1}
$$

The identities extend as identities of smooth forms on the resolution. For geometric intersections put $c=-R^2U^{m-2}/Z$. It is rational and lies in $[0,1]$ since $0\le k\le n\le a_m$.

For rational $0<u<1$ and $\delta\in\{1,-1\}$ define

$$
 W_\delta=U+\delta u R,\qquad M_\delta=\delta R+ucU ,
$$

and use the corresponding linear combinations of metrized classes. The weight $\bar W_\delta=(1-u)\bar U+u\bar D_\delta$ is nef, and its geometric class is big because $U$ is big. The $m-2$ other weights are $\bar U$. By (6.1) one has the geometric intersection $M_\delta W_\delta U^{m-2}=0$, while the curvature product has density $u(c-k/a_m)$ relative to $U^m$. Its integral is zero but its pairing with $f$ need not vanish.

### The vertical test

Let $\bar F$ be the trivial line bundle with $-\log\|1\|_\sigma=f_\sigma$ at every infinite embedding and with the trivial metric at finite places. It is integrable. Indeed, take a projective model and a relatively very ample line bundle with smooth positive curvature at infinity. A high tensor power dominates the curvature of $f_\sigma$ at each embedding. A common constant change of metric makes a generating family of sections small for both choices of metric. Their difference realizes $\bar F$. No estimate on this auxiliary power enters the argument.

Write $\operatorname{av}_\sigma$ for the normalized average over embeddings. In the arithmetic induction formula one factor $\bar F$ integrates $f_\sigma$ against the remaining curvature forms. A second factor inserts $dd^cf_\sigma$, so integration by parts gives minus the Dirichlet integral [Yuan, Sections 2.1 and 4.2]. Both conjugate embeddings occur with their usual weights. Apply the inequality in [YZ1, Theorem 3.2] on the smooth geometrically integral projective variety $Y$. The underlying bundle of $\bar F$ is trivial, so geometric primitivity holds for every rational $x$. We obtain

$$
 (\bar M_\delta+x\bar F)^2\,\bar W_\delta\,\bar U^{m-2}\le0 .
 \tag{6.2}
$$

Average over both signs, divide by $Z$, then pass to $u=1$ by polynomial continuity. The limit is a quadratic

$$
 -A_0+2xJ_0-x^2 E_0\le0
 \qquad (x\in\mathbf R).
$$

In the linear coefficient the constant $c$ pairs with a mean-zero function. In the quadratic coefficient the two $R$ terms cancel. Thus (5.1) gives

$$
 \begin{aligned}
 J_0&=-\operatorname{av}_\sigma\mathbf E_\sigma(fk)/a_m,
 &|J_0|&\ge\eta^2/(g^2a_m),\\
 E_0&=\frac1Z\operatorname{av}_\sigma\int_{Y_\sigma}
 df_\sigma\wedge d^c f_\sigma\wedge c_1(\bar U)^{m-1},
 &0\le E_0&\le 2g\ell K_0Db.
 \end{aligned}
 \tag{6.3}
$$

### Controlling the constant term

In the sign average, before taking the limit, the constant term times $Z$ is $(1+2u^2c)\bar R^2\bar U^{m-1}+u^2 c^2\bar U^{m+1}$. In particular

$$
 0\le A_0=
 \frac{-(1+2c)\bar R^2\bar U^{m-1}-c^2\bar U^{m+1}}{Z}.
$$

The sign of the estimate on $\bar R^2$ is important. Use both same-sign squares and mixed nef positivity [YZ1, Appendix] to obtain

$$
 (\bar U^2+\bar R^2)\bar U^{m-1}
 =\tfrac12(\bar D_+^2+\bar D_-^2)\bar U^{m-1}\ge0 .
$$

This bounds $-\bar R^2\bar U^{m-1}$ above by $\bar U^{m+1}$. Since $\bar U^{m+1}\ge0$ and $0\le c\le1$, we have $A_0\le3\bar U^{m+1}/Z$.

Apply the fundamental inequality [YZ2, Theorem 5.3.3] to the restriction of the external polarization on $V\times V$, whose pullback is $\bar U$. The projection formula preserves its top intersections. For every $s>\mu_N(V)$ a dense set of points of height at most $s$ remains dense after restriction to the open set where the resolution is an isomorphism. Its Cartesian square is dense and has height at most $2s$. Letting $s$ decrease to the infimum gives

$$
 A_0\le 3\bar U^{m+1}/Z\le 6(m+1)\mu_N(V).
 \tag{6.4}
$$

### Proof of the main theorem

**Proof of Theorem 1.1.** A quadratic of the displayed sign has $J_0^2\le A_0 E_0$, including the case $E_0=0$ by testing both signs of $x$. From (4.1), (6.3) and (6.4),

$$
 \begin{aligned}
 \frac{\eta^4}{g^4a_m^2}
 &\le J_0^2\le A_0E_0\\
 &\le 6(m+1)\frac{2\mu_L(V)}{b}\,2g\ell K_0Db\\
 &\le 24(m+1)g^2 K_0D\mu_L(V).
 \end{aligned}
$$

The factors $b$ and $1/b$ have canceled. Dividing by $24(m+1)g^2K_0 D$ gives (1.1). By Corollary 1.2 this proves the sharp effective Bogomolov conjecture in its degree formulation for transverse subvarieties. $\square$

## 7. Consequences for curves on abelian surfaces

**Corollary 7.1 (abelian surfaces).** Every transverse integral curve $C$ on a polarized abelian surface satisfies

$$
 \mu_L(C)\deg_L C\ge\frac{L^2}{95\,551\,488}.
$$

**Proof.** Apply Theorem 1.1 with $g=2$ and $n=r=1$. The numerical constant $(g/n)^n$ equals $2$, $K_0=16$, $\eta=1/6$ and $a_2=1$. The denominator is $24\cdot3\cdot2^6\cdot6^4\cdot16=95\,551\,488$. $\square$

**Corollary 7.2 (the elliptic square).** Let $E/\mathbf Q$ be an elliptic curve with origin $O$. On $E^2$ take $L=\mathcal O(E\times\{O\}+\{O\}\times E)$. Every transverse integral curve over $\overline{\mathbf Q}$ satisfies

$$
 \mu_L(C)\deg_L C\ge\frac{1}{47\,775\,744}.
$$

**Proof.** Both coordinate divisors have self-intersection zero, and they meet transversely at the origin. Hence $L^2=2$. Apply Corollary 7.1. $\square$

The calculation uses neither complex multiplication nor triviality of a translation stabilizer. The two numerical constants are consequences of the general argument. No optimality claim for their values is intended.

## Acknowledgments

The author used OpenAI’s Codex extensively in developing the argument, testing proposed deductions, preparing the manuscript and working on the Lean formalization. The author directed the investigation and selected the results for this preprint. Lean verifies the projective coordinate formulations of Theorem 1.1 and Corollaries 1.2, 7.1 and 7.2. The identification with abstract polarized abelian varieties remains outside Lean.

## References

- **[CVV]** S. Checcoli, F. Veneziano and E. Viada, [*A sharp Bogomolov-type bound*](https://arxiv.org/abs/1605.05198), arXiv 1605.05198.

- **[Conrad]** B. Conrad, [*Gross–Zagier revisited*](https://library.slmath.org/books/Book49/files/05conrad.pdf#page=5), MSRI Publications 49 (2004), Theorem 2.1(1).

- **[Galateau]** A. Galateau, [*Une minoration du minimum essentiel sur les variétés abéliennes*](https://ems.press/journals/cmh/articles/4203), Comment. Math. Helv. 85 (2010), Theorem 1.1 and the remark following it.

- **[Goel]** D. Goel, [*Effective Bogomolov conjecture proved for every abelian variety, up to logarithms*](https://hexagonmath.org/pdf/2612.03327v2), Preprint, second version (2026).

- **[Graf]** P. Graf, [*A Mehta–Ramanathan theorem for linear systems with basepoints*](https://arxiv.org/abs/1501.04210), Theorem 1.1.

- **[Lazarsfeld]** R. Lazarsfeld, [*Positivity in Algebraic Geometry II*](https://www.math.stonybrook.edu/robert.lazarsfeld/Reprints/Laz.PAG.Chapt6.pdf#page=57), Corollary 6.4.14.

- **[Milne]** J. S. Milne, [*Abelian Varieties*](https://www.jmilne.org/math/CourseNotes/AVc.pdf#page=20), Version 2.00, Chapter I, Theorem 2.9.

- **[Moonen]** B. Moonen, [*The endomorphism ring*](https://www.math.ru.nl/~bmoonen/BookAV/Endoms.pdf#page=10), Chapter XII, Proposition 12.25.

- **[Ullmo]** E. Ullmo, [*Positivité et discrétion des points algébriques des courbes*](https://annals.math.princeton.edu/articles/12900), Ann. of Math. 147 (1998), 167–179.

- **[Yuan]** X. Yuan, [*Adelic line bundles, arithmetic positivity and Diophantine geometry*](https://arxiv.org/abs/2606.27116), Sections 2.1 and 4.2.

- **[YZ1]** X. Yuan and S.-W. Zhang, [*The arithmetic Hodge index theorem for adelic line bundles*](https://web.math.princeton.edu/~shouwu/publications/hodge-index.pdf#page=12), Math. Ann. 367 (2017), Theorem 3.2 and Appendix.

- **[YZ2]** X. Yuan and S.-W. Zhang, [*Adelic line bundles on quasi-projective varieties*](https://arxiv.org/abs/2105.13587v9), Version 9, Theorem 5.3.3 and Section 6.1.

- **[Zhang]** S.-W. Zhang, [*Equidistribution of small points on abelian varieties*](https://annals.math.princeton.edu/articles/12893), Ann. of Math. 147 (1998), 159–165.
