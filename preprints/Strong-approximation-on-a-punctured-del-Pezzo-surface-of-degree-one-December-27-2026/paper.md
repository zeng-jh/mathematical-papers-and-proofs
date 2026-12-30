# Strong approximation on a punctured del Pezzo surface of degree one

Jinhong Zeng<br>
AI-generated preprint<br>
December 27, 2026

**Abstract.** Let $X$ be a degree-one del Pezzo surface over a number field with two conic fibrations whose geometric fibre classes have positive intersection. If $X$ satisfies strong approximation off a finite set $S$ containing the archimedean places, then so does the complement of any rational point. This gives a case of Wittenberg's arithmetic purity question. When the deleted point is critical for both fibrations, we vary the centre of a birational involution to move the point to a smooth fibre. A uniform local estimate on conics then lets us avoid the deleted point modulo every remaining prime while preserving the original approximation conditions. Lean verifies a coordinate formulation. We give the geometric and adelic identifications separately.

## 1. Introduction

Removing a rational point from a proper surface changes the approximation problem at infinitely many places. A rational point close to prescribed local points can still reduce to the deleted point at a prime where no approximation was requested. We show how to avoid all such coincidences on a degree-one del Pezzo surface with two conic fibrations.

For a smooth variety $V$ over a number field $k$, let $V(\mathbb A_k^S)$ denote the restricted product of $V(k_v)$ over $v\notin S$, with its adelic topology. Strong approximation off $S$ means that the diagonal image of $V(k)$ is dense in this space.

**Theorem 1.1.** Let $S$ be a finite set of places of $k$ containing all the archimedean places. Let $X$ be a smooth projective geometrically integral del Pezzo surface over $k$ with $K_X^2=1$. Suppose that $X$ admits two conic fibrations $\pi_1,\pi_2:X\to\mathbf P^1_k$ over $k$ with smooth conics as generic fibres and with geometric fibre classes satisfying $F_1\cdot F_2>0$. Assume that $X(k)$ is dense in $X(\mathbb A_k^S)$. For every $P\in X(k)$, putting $U=X\setminus\{P\}$, we have
$$
\overline{U(k)}=U(\mathbb A_k^S)
$$
in the restricted product topology of $U$. Neither fibre through $P$ is required to be smooth at $P$.

### Origins and consequences

Wittenberg [W, Question 2.11] asks whether strong approximation off $S$ survives the removal of a closed subset of codimension at least two from a smooth variety. Theorem 1.1 gives an affirmative answer for a single rational point on the surfaces above. The set $S$ stays fixed, even when both differentials $d\pi_1$ and $d\pi_2$ vanish at the point.

For a proper surface, a basic open set imposes conditions at only finitely many places. On $U$ one must in addition avoid the reduction of $P$ at every remaining place outside $S$, using a fixed integral model. A finite set of exceptional primes can be included among the places where one prescribes local conditions. It is essential that one can choose this set before choosing the rational point that meets them.

### The method and its antecedents

Zhang [Z, Lemma 3.1 and Remark 3.2] uses a rational curve through an approximating point to arrange integrality at the remaining places. Here the curve comes from a conic fibration. If the fibration is regular at the deleted point, a local parameter gives a uniform way to find points on nearby conics whose reductions avoid it. The conic itself is allowed to depend on the approximation conditions.

At a critical point the local parameter argument breaks down. We first move the point by a birational involution. The elementary transformations of conic bundles discussed by Kollár and Mella [KM, §32] motivate varying the centre. Our construction needs control over the image of one specified point as the centre varies. We obtain this control by computing two residual intersections on a quartic model.

### Proof overview

**1. Fix the exceptional places.** Section 2 uses a formal parameter at a regular point $M$ of the fibration. In the embedding by $-3K_X$ each smooth conic with a rational point is parametrized by binary sextics. After a change of parameter, a nonzero minor of degree at most six detects separation from $M$ on reduction.

**2. Correct the local conditions.** Section 3 transports the problem to a conic through the image of an approximating point. Only the primes where two distinct fibre labels coincide on reduction need further attention. Weak approximation on the parameter line handles all of them at once.

**3. Construct the involution.** Sections 4 and 5 give a quartic model near a critical point. A pair of residual intersections defines an exchange, and the reconstruction formulas return the exchanged point to the surface.

**4. Vary the centre.** Section 6 proves that the fibre label of the image of $P$ varies, including when the quartic drops to a cubic. Density on $X$ supplies a rational centre for which the image is on a smooth fibre. Section 7 relates the intrinsic statement to the coordinate theorem checked in Lean.

### Conventions

Fix $P$ and put $\pi=\pi_1$. A point $M$ is *regular for the fibration* if $d\pi_M\ne0$. A *move* is a birational self-map $\phi$ of $X$ over $k$, defined at $P$, for which $M=\phi(P)$ is regular for the fibration. If $P$ is regular we take the identity. We retain both fibrations and their intersection hypothesis in the statement, although the construction of the move uses the chosen fibration. The *label* of a fibre is its point on $\mathbf P^1_k$.

## 2. Integral points on a moving conic

Fix a projective embedding over $k$. At a finite place $v$, write $x\equiv_v p$ for equality of the projective reductions obtained by scaling each vector to be primitive. Write $\mathcal O_v$ for the valuation ring in $k_v$ and $\kappa_v$ for its residue field. For the closure of $X$ in projective space over the integers with the section of $P$ removed, the integral set is
$$
I_v(P)=\{x\in X(k_v):x\not\equiv_v P\}.
$$
Indeed, the projective point extends uniquely by properness and it avoids the section precisely when its closed point does. These sets are open. Different choices of model agree away from finitely many places after spreading out the identity. We use this model throughout.

**Lemma 2.1 (uniform escape).** Suppose $M\in X(k)$ is regular for $\pi$. Use the embedding by $-3K_X$. There is a finite set $B$ of finite places, depending on $X,\pi,M$ and the embedding, with the following property. For every smooth geometric conic fibre defined over $k$ with a point $Y\in X(k)$, and each $v\notin B$, the fibre has a $k$-point whose reduction differs from that of $M$.

*Proof.* Write $A=-K_X$. The embedding is recalled in Section 4. For a smooth fibre $C$ we have $C^2=0$ and $A\cdot C=2$ by adjunction. The point $Y$ splits the conic. An isomorphism $\mathbf P^1_k\to C$ in the given embedding is thus represented by seven binary sextics without a common zero. We choose it to take infinity to $Y$ and write $G(T)$ for the dehomogenized tuple. We make no integrality assumption on its coefficients.

Choose an affine chart around $M$ in the projective embedding and a base coordinate regular at $\pi(M)$. Since $X$ is smooth and $d\pi_M\ne0$, one can choose an affine projective coordinate $h$ whose differential together with that of the base coordinate is a basis at $M$. The pair $(\pi,h)$ in these coordinates is étale near $M$. Over the integers with finitely many primes inverted the chart, the two functions and an étale neighbourhood of the section all extend. This follows by clearing the finitely many equations and inverting a Jacobian minor that is nonzero at $M$. Include those primes and the places with fewer than seven residue elements in $B$. The choice is now fixed.

If $Y\not\equiv_v M$ we are done. Otherwise the integral section of $Y$ lies in this neighbourhood at $v$. Put $R=\mathcal O_v$. There is a formal arc on the fibre through $Y$, with parameter $s$, satisfying
$$
\pi(Z(s))=\pi(Y),\qquad h(Z(s))=h(Y)+s,\qquad Z(0)=Y.
$$
Indeed the étale lifting property over $R[s]/(s^{n+1})$ lifts the prescribed pair successively from $s=0$. Equivalently, each new coefficient solves a linear system with the same invertible Jacobian. In the chosen affine chart the projective tuple $Z(s)$ has one coordinate equal to $1$, and its reduction is nonconstant.

Over the fraction field of $R[[s]]$ the arc has a finite parameter $\tau$ on the conic since it is not identically $Y$. We may write
$$
\tau=a+b\,N(s)/D(s),\qquad a,b\in k_v,\quad b\ne0,
$$
where $N,D\in R[[s]]$ have nonzero reductions of different orders in $s$. For a nonzero series with bounded denominators, its content means a scalar of minimum coefficient valuation. Write $\tau=U/V$ with $U,V\in R[[s]]$, dividing both series by the content of $V$ so that $V$ is primitive. Take $n$ to be the order of its reduction, set $a=U_n/V_n$ and divide $U-aV$ by its content $b$. The resulting numerator $N$ is nonzero since the arc varies, and its coefficient at $n$ is zero. This proves the assertion with $D=V$. Consequently $\bar N/\bar D$ is transcendental over $\kappa_v$, since its order is nonzero.

Multiply $G(a+bT)$ by a common scalar so that the resulting tuple $J(T)$ is integral and at least one coefficient is a unit. The tuple
$$
D(s)^6 J\bigl(N(s)/D(s)\bigr)
$$
has entries in $R[[s]]$ and nonzero reduction by transcendence. All its two-by-two minors with $Z(s)$ vanish. Hence $\bar J$ cannot be projectively constant at $\bar M$, since $\bar Z$ varies. Some minor of $\bar J(T)$ with $\bar M$ is a nonzero polynomial of degree at most six. One of seven distinct residue samples makes it nonzero. A lift supplies a local point separated from $M$, and separation is open. Density of $k$ in $k_v$ applied to the original parameter supplies a rational point as required. $\square$

The exceptional set in Lemma 2.1 was fixed before choosing $C$, $Y$ or its parameter. Clearing the coefficients of a single parametrization and discarding the primes of bad reduction of that parametrization would lose this order of choices.

## 3. From a move to approximation

**Lemma 3.1 (choosing a centre).** With $P\in X(k)$ fixed and under the density hypothesis of Theorem 1.1, every nonempty $k$-open of $X$ contains a $k$-point.

*Proof.* The rational mark supplies a local point at every place. At one finite place outside $S$, the points of the open are dense in $X(k_v)$. Indeed a proper closed subset of a smooth geometrically integral variety has empty interior in a local analytic chart. A regular function vanishing on a ball has zero power series there and hence zero germ, by injectivity into the completed local ring. Prescribe this one open condition and use density on the product. $\square$

**Proposition 3.2 (transport and approximation).** If a move exists, the conclusion of Theorem 1.1 holds at $P$.

*Proof.* Write $\psi=\phi^{-1}$ and $M=\phi(P)$. On a neighbourhood of $P$ represent $\phi$ and $\pi\phi$ by projective tuples of homogeneous forms, each tuple of a common degree and nonvanishing at $P$. Such tuples are obtained by taking affine coordinates about the image, clearing denominators that are units at $P$, and homogenizing. Write $L$ for the pair representing $\pi\phi$, and $u_0=\pi(M)$.

Enlarge the fixed set $B$ of Lemma 2.1 so that all forms have integral coefficients and both tuples have primitive values on a fixed primitive representative of $P$ away from $B$. For $v\notin B$ and $x\equiv_v P$, these tuples are defined at $x$ and
$$
\phi(x)\equiv_v M,\qquad [L(x)]\equiv_v u_0.
$$
This follows by scaling the two input vectors to agree modulo the maximal ideal. In particular, if $L(x)\wedge u=0$ for a projective label $u$, a collision at $P$ forces $u\equiv_v u_0$. Here the wedge is the determinant of two vectors of length two.

Take a nonempty basic adelic box with open conditions $W_v\subset U(k_v)$ at a finite set $T$ disjoint from $S$, and $I_v(P)$ at all other places outside $S$. Enlarge the set of tests to $E=T\cup(B\setminus S)$, imposing $I_v(P)$ at each added place. Consider the nonempty $k$-open of points $Q$ away from $P$ where $\phi,\psi$ are inverse at $Q,\phi(Q)$, the displayed tuples are defined, and $u=\pi(\phi(Q))$ differs from $u_0$ and has smooth geometric conic fibre. It is nonempty by birationality and generic smoothness. Lemma 3.1 gives one point of this open. At an auxiliary place outside $S\cup E$ it is integral in $U$, since distinct rational projective points have distinct reductions almost everywhere. Add this place to $E$, requiring both integrality and membership in the open there. All conditions on $E$ are nonempty and open in $X(k_v)$. Density now gives a rational $Q$ satisfying them, necessarily in the chosen open.

Set $Y=\phi(Q)$. Parametrize $C=\pi^{-1}(u)$ over $k$ by $g:\mathbf P^1\to C$ with $g(0)=Y$. The composite $\psi g$ is defined at $0$ and extends to a morphism $c:\mathbf P^1\to X$ by properness and regularity of the source curve. Thus $c(0)=Q$. On a dense open of the line we have $\phi c=g$ and $L(c(t))\wedge u=0$. The latter identity extends everywhere as a homogeneous equation. It excludes $P$ from the entire image of $c$ since $L(P)$ represents $u_0\ne u$.

The set
$$
R_Q=\{v\notin S\cup E:u\equiv_v u_0\}
$$
is finite. For each of its places, Lemma 2.1 supplies a point of $C$ separated from $M$. The corresponding local parameter open meets the affine line away from the finitely many exceptions to $\phi c=g$, because a nonempty open over $k_v$ is infinite. On this smaller open $c(t)$ is separated from $P$ by the forward reduction implication. At places in $E$ take $t$ close enough to $0$ to retain the conditions at $Q$. At every remaining place outside $S$, the wedge identity guarantees separation for every parameter.

Weak approximation on the affine line gives a single $t\in k$ meeting the finitely many parameter conditions. Then $c(t)$ is in the original box. Every added test imposed integrality, so the set excluded from approximation is still $S$. $\square$

## 4. A quartic coordinate for the conic fibration

We construct a move when $d\pi_P=0$. Geometric arguments in this section may be read over $\bar k$. All choices used to define the final family will be over $k$.

**The anticanonical pencil.** Put $A=-K_X$. The degree-one anticanonical ring theorem [VZ, Proposition 2.3] gives a sextic in weights $1,1,2,3$ over $k$. We use the short form
$$
w^2=z^3+A_4(x,y)z+B_6(x,y).
$$
Here $A_4,B_6$ are binary forms of the indicated degrees. To explain the normalization, the two weight-one generators have a common zero scheme of length one. Indeed every geometric member of $|A|$ is integral by ampleness and $A^2=1$, and two distinct members intersect in length one. Write $O$ for this rational base point. The generators $z,w$ are both nonzero there. For $n=2,3$ the Koszul sequence for $x,y$ and Kodaira vanishing of $H^1(X,(n-2)A)$ identify sections vanishing there with $xH^0((n-1)A)+yH^0((n-1)A)$. The new generator in each degree lies outside that space.

Both pure coefficients of $z^3,w^2$ in the relation are nonzero. Evaluation at $O$ rules out just one vanishing. If both vanished, the relation would be $xP_5+yQ_5$. Exactness of the same Koszul sequence gives $(P_5,Q_5)=(yT_4,-xT_4)$ as sections, hence as polynomials since there are no relations below degree six. This contradicts a nonzero relation. In characteristic zero we can complete the square, replace $(z,w)$ by $(cz,cw)$ when the leading coefficient of $z^3$ is $c$, and translate $z$ by a quadratic to remove $z^2$.

The embedding by $3A$ has coordinates
$$
[x^3:x^2y:xy^2:y^3:xz:yz:w].
$$
These generate the third Veronese ring. Reduce powers $z^3$ by the equation. For a remaining power $z^i$, $i=1,2$, weight divisible by three leaves at least $i$ linear factors in $x,y$ to pair with it after removing powers of $w$. The rest groups into cubics. This proves the embedding assertion used in Lemma 2.1.

**Lemma 4.1 (location of a critical point).** The fibration is regular at $O$. If it is critical at $P$, the unique member $E$ of $|A|$ through $P$ is smooth at $P$, and $\pi(P)\ne\pi(O)$.

*Proof.* All fibres have $A$-degree two and arithmetic genus zero by adjunction and linear equivalence. An integral geometric fibre of arithmetic genus zero is smooth. In a reducible or nonreduced fibre every component has $A$-degree one. Such a component cannot pass through $O$. Otherwise the restrictions of the two pencil sections to its normalization have a common zero in degree one, so they are proportional. A member of $|A|$ would contain the component and hence equal it, impossible since the restriction of $\pi$ to a member has degree two. In fact no member can be vertical, by its intersection two with a general fibre.

At a critical point the fibre equation lies in the square of the maximal ideal of the smooth surface. Its intersection with $E$ has total length two. If $E$ were singular there, the local quotient would surject onto the quotient by that square, of length three. Thus $E$ is smooth at $P$ and all the intersection length is at $P$. The fibre misses $O$. $\square$

Choose an affine coordinate $t$ on the target of $\pi$ with pole at $\pi(O)$ and $t(P)=0$. Write the same letter for its pullback. With $x,y$ fixed on the non-base part of a pencil member, use the derivation
$$
\partial=2w\,\partial_z+(3z^2+A_4)\,\partial_w,\qquad r=\partial t.
$$
It annihilates the sextic equation and has weight one. Thus $r$ is regular of weight one wherever $t$ is finite.

**Lemma 4.2 (quartic and reconstruction).** There are binary quadratic forms $q_0,\ldots,q_4$ over $k$ and a linear form $\alpha$ with $q_4=\alpha^2$, such that for finite $t$
$$
r^2=Q(x,y,t)=\sum_{i=0}^4 q_i(x,y)t^i.
$$
On this locus the original coordinates are recovered by
$$
\begin{aligned}
2z&=\alpha r+q_4t^2+\tfrac12q_3t+\tfrac16q_2,\\
w&=\tfrac12(q_4t+q_3/4)r+
\alpha\bigl(q_4t^3/2+3q_3t^2/8+q_2t/4+q_1/8\bigr).
\end{aligned}
$$

*Proof.* First take a general smooth member of the pencil. It is a plane cubic with origin $O$ in the usual Weierstrass coordinates. General members are smooth by Bertini away from $O$ and by the simple base intersection at $O$. The poles of $t$ on this member are $O+R$ with $R\ne O$, by Lemma 4.1 and transversality for a general tangent direction at $O$. The functions $1,t$ span the complete degree-two system. Lines through the point $-R=(z_0,w_0)$ cut this system after removing their fixed point, since $O+R+(-R)$ is a line section. The vertical line gives the pole divisor. Hence the slope is $m=\alpha t+\gamma$ with $\alpha\ne0$, and
$$
w=mz+n,\qquad n=w_0-mz_0 .
$$
Here $\alpha,\gamma$ initially refer to this member with a chosen normalization of $x,y$.

The residual equation after dividing the cubic by $z-z_0$ is
$$
z^2+(z_0-m^2)z+A_4+z_0^2-m^2z_0-2mn=0 .
$$
Differentiating $w=mz+n$ along the cubic gives $\alpha r=2z+z_0-m^2$ after cancellation of $z-z_0$. Thus $r^2$ is the discriminant of the displayed quadratic divided by $\alpha^2$. Its coefficients from degree four down to degree one are
$$
\alpha^2,\quad 4\alpha\gamma,\quad 6(\gamma^2-z_0),\quad
(4\gamma^3-12\gamma z_0+8w_0)/\alpha .
$$
Substitution gives the two reconstruction formulas. The linear form $\alpha$ is the first derivative of $1/t$ at $O$ in the direction $(x,y)$. In the local normalization $z=w$ at $O$ we have $z=w=1+O(\mu^4)$ along $(\mu x,\mu y)$. Substituting the rescaled coordinates into $1/t=\alpha(z-z_0)/(w-\gamma z-n_0)$ with $n_0=w_0-\gamma z_0$ on the normalized cubic gives $\mu\alpha+O(\mu^2)$. This identifies $\alpha$ over $k$ and on all directions at once.

For a general finite label $t$, the smooth fibre $C$ misses $O$ and maps by $[x:y]$ to the pencil line with degree two. On $C$, $r^2$ is a section of $2A$, the pullback of $\mathcal O(2)$ on that line. It has equal values on the two sheets over general directions by the discriminant computation, using the same representative $(x,y)$. After dividing by $y^2$ the invariant rational function descends along this separable double cover. The resulting section downstairs has no pole, since a pole would remain a pole on pullback. It is a binary quadratic.

Interpolate these quadratics at five distinct general labels. On general directions the resulting polynomial in $t$ is the quartic just computed. Its coefficients are unique, so Galois invariance gives them over $k$. All three identities hold on a dense open and are regular wherever $t$ is finite. Thus they also hold on singular pencil members and where $\alpha=0$. $\square$

## 5. Exchanging two residual intersections

Choose a $k$-affine coordinate $s$ on the pencil line centred at the member through $P$, normalizing a linear combination of $x,y$ to one. In this chart Lemma 4.2 reads
$$
r^2=F(t)+sG(t)+s^2D(t),\qquad [t^4]Q=(e+fs)^2
$$
for polynomials of degree at most four and scalars $e,f$. The point $P$ has coordinates $(s,t,r)=(0,0,0)$ by criticality.

**Lemma 5.1 (the branch at the mark).** In these coordinates
$$
F(t)=at+bt^2+ct^3+e^2t^4,\qquad
a\ne0,\qquad (e,c)\ne(0,0),\qquad G(0)=0 .
$$
The quartic chart identifies an open neighbourhood of $P$ with an open on this surface.

*Proof.* On the marked member $E$, $t$ is a separable function of degree two. The derivation $\partial$ is nonzero at $P$ by Lemma 4.1. On the function field of $E$, differentiating $r^2=F(t)$ and cancelling $r=\partial t\ne0$ gives $2\partial r=F'(t)$. If $\partial r$ vanished at $P$, both $\partial z$ and $\partial w$ would vanish there by reconstruction, since $\partial t(P)=0$. This is impossible. Hence $F'(0)\ne0$. If $e=c=0$, the formula for $2z$ would be constant on $E$, which contradicts its cubic equation. The function $s$ is a local parameter transverse to $E$ at $P$. Differentiation on $X$ at $P$, using $r(P)=0$ and $dt_P=0$, now gives $G(0)=0$.

The equation is irreducible since its right side has a simple zero at the origin and hence is not a square in the rational function field. The projection to $(s,t)$ is dominant by the degree-two restriction to general pencil members. Since the irreducible quartic surface is finite over this plane, the image of $X$ in the surface is dense. The reconstruction formulas give its inverse on this image. They satisfy the surface equation identically and the inverse identities wherever the return chart is defined, by density. At the mark the reconstructed point is $P$ itself and the chart is defined. This proves the local assertion. $\square$

The aim is to vary the image of the origin on this chart. We use a centre on the surface, allowing both its coordinates $s,t$ to vary. Only to test the domain and variation will we specialize the centre to $s=0$.

**The pencil through a centre.** Let $(s_0,t_0,\rho)$ be a centre with $\rho\ne0$. Set $z'=s-s_0$ and $T=t-t_0$ and expand the equation as
$$
r^2=F_0(T)+z'G_0(T)+(z')^2D_0(T).
$$
Thus $F_0(0)=\rho^2$ and the coefficient of $T^4$ on the right is $(b_0+fz')^2$ with $b_0=e+fs_0$. Define
$$
\begin{aligned}
L_0(T)&=\rho+F_0'(0)T/(2\rho)+b_0T^2,\\
L_1(T)&=G_0(0)/(2\rho)+fT^2,\\
Z&=(r-L_0-z'L_1)/T^2,\qquad \epsilon=z'/(TZ).
\end{aligned}
$$
Substitute $z'=\epsilon TZ$ and $r=L_0+z'L_1+T^2Z$. The equation after division by $T^2$ is
$$
\begin{aligned}
A_* Z^2+B_* Z+C_*&=0,\\
A_*&=\epsilon^2D_0-(\epsilon L_1+T)^2,\\
B_*&=\epsilon(G_0-2L_0L_1)/T-2L_0,\\
C_*&=(F_0-L_0^2)/T^2 .
\end{aligned}
$$
The constant term in the numerator for $B_*$ vanishes and the numerator for $C_*$ vanishes to order at least two. The leading square cancels the top powers, giving degrees at most $3,2,1$ respectively in $T$. Consequently
$$
W=2A_*Z+B_*,\qquad W^2=\Delta(T)=B_*^2-4A_*C_*=\sum_{i=0}^4\Delta_iT^i .
$$
The polynomial $C_*$ is independent of $\epsilon$. When it is linear let $\lambda$ be its root. Set $\nu=B_*(\lambda)$ and $m=\Delta'(\lambda)/(2\nu)$.

**Lemma 5.2 (exchange).** Suppose the quantities above are defined with $T Z A_*(T)\nu(T-\lambda)\ne0$. Take the unique $h$ for which
$$
W=H_h(T),\qquad H_h(V)=h(V-\lambda)^2-\nu-m(V-\lambda).
$$
When $h^2\ne\Delta_4$, put
$$
T'=2\lambda-T+\frac{2mh+4\lambda\Delta_4+\Delta_3}{h^2-\Delta_4},\qquad
W'=H_h(T').
$$
When $A_*(T')\ne0$, recover $Z'=(W'-B_*(T'))/(2A_*(T'))$ and then recover the shifted pencil coordinate and ordinate by the substitution above with $T',Z'$. This gives an involution wherever both evaluations are defined with the stated nonvanishings.

*Proof.* The polynomial $H_h(V)^2-\Delta(V)$ is divisible by $(V-\lambda)^2$, since $\Delta(\lambda)=\nu^2$ and $2\nu m=\Delta'(\lambda)$. In the variable $V-\lambda$ the remaining quadratic has leading coefficient $h^2-\Delta_4$ and linear coefficient $-2mh-4\lambda\Delta_4-\Delta_3$. The formula interchanges its two roots by their sum. The second point therefore satisfies the discriminant equation. Recovery gives the original surface equation and preserves $\epsilon$ when $T'Z'\ne0$. Provided $T'\ne\lambda$, the second point determines the same $h$. The same exchange then returns the starting point, including its ordinate. $\square$

All operations are rational over $k$ in the centre and the input. Lemma 5.2 alone leaves open whether the mark belongs to the domain for any centre. We address that issue next.

## 6. Variation at the critical point

**Proposition 6.1 (a moving image).** There is a nonempty $k$-open of centres in $X$ for which the exchange gives a birational involution defined at $P$ and at its image. The label of that image under $\pi$ varies nontrivially with the centre.

*Proof.* Work first on the geometric marked member and use the unshifted coordinate $t$. Write the centre as $(0,x_0,\rho)$, where $\rho^2=F(x_0)$. Here $x_0$ is a fibre label, unrelated to the weight-one coordinate $x$. This curve is integral by the simple zero of $F$. It is birational to $E$ by Lemma 5.1, so we may work at its generic point. Define
$$
d=\frac{F'(x_0)}{2\rho},\qquad
L(t)=\rho+d(t-x_0)+e(t-x_0)^2,\qquad
\ell=c+4e^2x_0-2ed .
$$
The polynomial $F-L^2$ has a double zero at $x_0$ and degree at most three. Comparing its cubic and constant coefficients gives
$$
F(t)-L(t)^2=(t-x_0)^2\ell(t-u),\qquad
u=\frac{L(0)^2}{x_0^2\ell},\qquad v=L(u).
$$
In particular $v^2=F(u)$. We check first that $\ell\ne0$ and $u$ varies. Near the smooth branch $(x_0,\rho)=(0,0)$, use $\rho$ as uniformizer. Then $x_0\sim\rho^2/a$ and $L(0)\sim\rho/2$, where $\sim$ means equality of leading terms. If $e\ne0$ we have $\ell\sim-ea/\rho$ and $u\sim-a/(4e\rho)$. If $e=0$ then $\ell=c\ne0$ and $u\sim a/(4cx_0)$. In both cases $u$ has a pole and $v$ is generically nonzero.

The second parabola is tangent at $(u,v)$ and passes through the origin. Put
$$
d_u=F'(u)/(2v),\qquad j=(u d_u-v)/u^2,\qquad
H(t)=v+d_u(t-u)+j(t-u)^2 .
$$
The double zero at $u$ and the zero at $0$ give
$$
F(t)-H(t)^2=(t-u)^2(e^2-j^2)t(t-y_0),\qquad
y_0=Y(u),
$$
where
$$
Y(U)=\frac{4aF(U)}
 {(-a+cU^2+2e^2U^3)^2-4e^2U^2F(U)} .
$$
Indeed $j=(uF'(u)-2F(u))/(2vu^2)$ and comparison of the coefficient of $t$ gives $y_0=a/(u^2(j^2-e^2))$. The denominator displayed for $Y$ has constant coefficient $a^2$. Thus $j^2\ne e^2$ generically and $Y(U)\sim4U$ at zero. In particular $y_0$ varies and differs generically from $u$.

We also need $y_0\ne x_0$. If $e\ne0$ the terms of degrees six and five in the denominator of $Y$ cancel. The numerator has degree four, so $Y$ cannot vanish at infinity. Since $u$ has a pole as $x_0$ tends to zero, $y_0$ cannot be $x_0$. If $e=0$ then $Y(u)\sim4a/(cu)\sim16x_0$ at the same branch. This proves the distinction also in the cubic case.

**Checking the two evaluations.** For the input $P$ we have $T=-x_0$, $Z=-L(0)/x_0^2$ and $\epsilon=0$. On this slice the formulas simplify to
$$
A_*=-T^2,\quad B_*=-2L(t),\quad C_*=\ell(t-u),\quad
W=-2r,\quad \Delta=4F(t).
$$
Hence $\lambda=u-x_0$ and $\nu=-2v$. The parabola $H_h$ in Lemma 5.2 is exactly $2H(t)$ after translation, with $h=2j$. The second residual intersection sends $P$ to
$$
(s,t,r)=(0,y_0,-H(y_0)).
$$
The leading coefficient test is $4(j^2-e^2)\ne0$. At the new input $T'=y_0-x_0\ne0$ and $T'-\lambda=y_0-u\ne0$. Its $Z'$ is nonzero, since $F(y_0)-L(y_0)^2=(y_0-x_0)^2\ell(y_0-u)\ne0$. At the first input $u\ne0$ supplies $T\ne\lambda$. All these tests hold at the generic centre. The image lies in the return chart generically, since its label varies and the omitted locus on the integral marked curve is finite. Thus the original surface coordinates can be recovered in both directions.

Require the finitely many denominators and chart tests for the centre, for $P$ and for its image to be nonzero. These are open conditions over $k$ on the surface of centres, and the geometric calculation proves their simultaneous nonemptiness. For a fixed centre there, the two compositions are identities on an open neighbourhood of $P$ by Lemma 5.2 and reconstruction. In particular the map is dominant and birational, with itself as rational inverse. Its label at $P$ cannot be constant on the surface of centres since it already varies on the test curve. This proves the proposition without asking for a second rational point of $E$. $\square$

### Proof of the main theorem

**Proof of Theorem 1.1.** If $d\pi_P\ne0$ take the identity. Otherwise apply Proposition 6.1. Smooth geometric conic fibres occur off a finite closed subset of the base by spreading out the generic conic. Remove the inverse image of that subset under the varying label, and also the inverse image of $\pi(P)$. This leaves a nonempty $k$-open. Lemma 3.1 supplies a rational centre there, giving a move whose image of $P$ is on a smooth fibre. Proposition 3.2 now applies. Since $P$ was arbitrary, this proves the required density for every puncture with the same $S$. $\square$

## 7. The coordinate theorem and its geometric interpretation

The accompanying Lean 4 declaration is `Research.main_result : Research.Target`. Its inputs are a number field, a finite set of finite places, a short weighted sextic with smooth punctured cone, two chart families satisfying the conic and intersection conditions, and density for the unpunctured surface. It gives the restricted product assertion for every rational representative of the mark. We explain the passage from Theorem 1.1 to these inputs and back to the conclusion. This passage is external to the Lean declaration.

### Points and maps

Section 4 gives the sextic and projective embedding over $k$. The punctured cone is locally the product of the surface with $\mathbf G_m$. Indeed one may normalize $x$, $y$ or $w/z$ to one wherever the chosen function is defined and nonzero. These weight-one functions cover the cone by its equation. This proves smoothness of the cone off zero and gives representatives for all field points. Equality of points is proportionality of the seven embedding coordinates. A nonzero two-by-two minor detects distinct points.

For either morphism $\pi_i$, put $\mathcal L=\pi_i^*\mathcal O(1)$. For large $n$ choose finitely many generating sections of $\mathcal O_X(3nA)\otimes\mathcal L^{-1}$ by ampleness. Multiplying each by the two coordinate sections of $\mathcal L$ gives a pair of forms of equal degree $n$ in the seven coordinates, by third Veronese generation. The pairs cover the surface and agree on overlaps. Off finitely many geometric labels the whole fibre is a smooth conic, hence a projective line over $\bar k$. Its embedding degree is six by adjunction, giving the required parametrizations with no simultaneous zero. If any pair of geometric labels were omitted by $(\pi_1,\pi_2)$, the corresponding effective fibres would be disjoint, contradicting $F_1\cdot F_2>0$. This supplies the joint-image condition used in the statement.

### The topology

At each completion the topology on representatives is generated by pullbacks of open sets in the seven-dimensional vector space invariant under nonzero scalar multiplication. On nonzero vectors these are exactly the inverse images of projective opens, as one sees by normalizing each nonzero coordinate in turn. Thus all representative opens are saturated, and the surjection onto the projective points preserves and reflects density. This applies also to the punctured locus.

In the formal integral test a nonzero minor must have absolute value at least that of every product of one coordinate from each of the two vectors. After primitive normalization the maximum product has absolute value one, and every minor has absolute value at most one. A unit minor is exactly distinct projective reduction. The local integral sets therefore pull back to the prescribed ones. Surjectivity and saturation apply to restricted product boxes as well, so density passes from the projective product to the representative hypothesis and from the representative conclusion to $U(\mathbb A_k^S)$. A fixed nonzero rational minor ensures integrality almost everywhere. All infinite places have already been excluded, so the finite places recorded in the statement are precisely the finite part of $S$.

### Comparison of arguments

The proof above uses intrinsic geometry to shorten several coordinate calculations. For example, Lemma 2.1 uses an étale chart where the formal proof lifts a power series by solving linear equations coefficient by coefficient. The formal proof of the critical move records a double cover explicitly. To see the connection, shrink to an invariant affine open containing the exchanged points $P,M$ where the involution $\sigma$ is regular. Such an open is obtained by taking a common affine neighbourhood inside the isomorphism locus and intersecting it with its translate. The intersection is affine by separatedness. For a regular function $g$ separating $P,M$, invert $d^2$ where $d=g-\sigma^*g$. On the resulting ring $B$ one has
$$
B=B^\sigma\oplus dB^\sigma,\qquad
b=\frac{b+\sigma^*b}{2}+d\,\frac{b-\sigma^*b}{2d}.
$$
The evaluations at the two points agree on the invariant ring and differ on the unit $d$. This is the second point in the formal proof. In the geometric argument we can use the involution itself as the move.

### Correspondence with Lean declarations

The following locations in the archived `Proof.lean` give entry points to the corresponding arguments. Names are relative to the namespace `Research`.

| Argument | Lean declaration | Line |
|---|---|---|
| Restricted product boxes | `strongOff_iff_box` | 846 |
| Lemma 2.1 | `smoothFibreEscape` | 14527 |
| Proposition 3.2 | `PencilData.strongOff` | 1207 |
| Lemmas 4.1 and 4.2 | `critical_mark`, `PoleChart.model` | 16431, 20881 |
| Lemma 5.1 | `marked_quartic` | 22717 |
| Lemma 5.2 | `SwapPencil.swap_involutive` | 23363 |
| Proposition 6.1 | `critical_family` | 25599 |
| Second point | `secondPointExistence` | 25612 |
| Theorem 1.1 in coordinates | `main_result` | 25615 |

The type check and axiom report apply to the coordinate theorem. The geometric and adelic identifications in this section lie outside the formal statement.

## Acknowledgments

The author used OpenAI’s Codex to develop the geometric and arithmetic arguments, formalize the coordinate theorem in Lean and prepare the manuscript. The author directed the investigation and selected the results for this preprint.

## References

[KM] János Kollár and Massimiliano Mella. *Quadratic families of elliptic curves and unirationality of degree 1 conic bundles*. [arXiv:1412.3673v2, §32](https://arxiv.org/pdf/1412.3673v2#page=12).

[VZ] Anthony Várilly-Alvarado and David Zywina. *Arithmetic $E_8$ lattices with maximal Galois action*. [Proposition 2.3, p. 7](https://pi.math.cornell.edu/~zywina/papers/E8lattice.pdf#page=7).

[W] Olivier Wittenberg. *Rational points and zero-cycles on rationally connected varieties over number fields*. [arXiv:1604.08543v3, Question 2.11](https://arxiv.org/pdf/1604.08543v3#page=14).

[Z] Chen Zhang. *Arithmetic Purity of Strong Approximation for Certain del Pezzo Varieties*. [arXiv:2612.19883v1, Lemma 3.1 and Remark 3.2](https://arxiv.org/pdf/2612.19883v1#page=6).
