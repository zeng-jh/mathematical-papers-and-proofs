# Smooth reduction of the period-nine quotient

Let $x$ and $c$ be indeterminates, and let $f_c(x)=x^2+c$. Write $f_c^{\circ n}$ for the $n$-fold iterate of $f_c$ under composition. Define
$$
\Phi_9(x,c)=\frac{f_c^{\circ 9}(x)-x}{f_c^{\circ 3}(x)-x}
\in\mathbf Z[x,c].
$$

Set $R=\mathbf Z[x,c]/(\Phi_9)$ and $Y_1(9)=\operatorname{Spec}R$. The cyclic group $C_9=\mathbf Z/9\mathbf Z$ acts on $Y_1(9)$ by sending a generator to the map
$$
(x,c)\longmapsto (x^2+c,c).
$$

Form the affine quotient over $\mathbf Z$ by taking the invariant ring
$$
Y_0(9)=\operatorname{Spec}\bigl(R^{C_9}\bigr).
$$

> **Question.** For each prime $p\in\{3,7,19,73\}$, determine whether the special fibre
> $$
> Y_0(9)\times_{\operatorname{Spec}\mathbf Z}\operatorname{Spec}\mathbf F_p
> $$
> is smooth over $\mathbf F_p$. Justify your answer for each prime.
