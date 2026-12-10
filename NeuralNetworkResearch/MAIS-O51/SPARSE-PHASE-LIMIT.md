# Global phase diagram on the high-sparsity scale

Consider the two-feature tied, biased model of [MAIS-O51](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O51.md). Fix the second importance $I>0$, put $q=1-S$, and set $\lambda=rq/3$ for fixed $r>0$. Let $V_q$ be the infimum of $L_1+I L_2+2\lambda w_1^2 w_2^2$. Then
$$
\lim_{q\downarrow0}\frac{3V_q}{q}=
\begin{cases}
\displaystyle\frac{2Ir-(1+I)r^2}{I-r^2},&0<r<\min(1,I),\\[3pt]
\min(1,I),&r\ge\min(1,I).
\end{cases}
$$
In the open mixed region every global optimum has opposite signs for all sufficiently small $q$. The squared magnitudes converge to $I(1-r)/(I-r^2)$ and $(I-r)/(I-r^2)$ respectively. In particular, with unequal importance they are unequal for sufficiently small $q$. Here *opposite* describes signs, with no equality of magnitudes imposed. For fixed $r>\min(1,I)$ all minimizers are exactly best pure storage for sufficiently small $q$.

Define the **global threshold** for onset of best pure storage by
$$
\lambda_{\rm pure}(I,1-q)=\sup\left(\{0\}\cup
\{\lambda>0:\ \exists\text{ mixed network with value strictly below }
B=\min(1,I)v\}\right).
$$
Its leading term is exact:
$$
\lim_{q\downarrow0}\frac{\lambda_{\rm pure}(I,1-q)}q
=\frac{\min(1,I)}3 .
$$
No finite-$q$ equality at the transition is assumed. The existence of opposite-sign global optimizers below each fixed subcritical scaled penalty and exclusion of all mixed optima above the variance bound gives the same leading constant for the supremum of positive penalties admitting an opposite-sign global optimizer.

## Reduction of the full variational problem

Write $a_i=w_i^2$, $A=\min(a_1,1)$, $D=\min(a_2,1)$, and let $\beta_i$ be output biases. Pure storage has value $B=O(q)$, so it suffices for the lower bound to treat sequences with objective at most $B+o(q)$. The input $(0,0)$ has probability $(1-q)^2$. Its loss implies $(\beta_i)_+=O_I(\sqrt q)$. When only coordinate $i$ is sampled from the uniform law, its own prediction is $(a_i x+\beta_i)_+$. If $a_i\le1$, the residual is bounded below by $(1-a_i)x-(\beta_i)_+$, and its square is at least $((1-a_i)x-(\beta_i)_+)_{+}^{2}$. Integration bounds its mean square below by $(1-a_i)^2/3-O_I(\sqrt q)$ uniformly in $0\le a_i\le1$. If $a_i>1$, simply use zero. The two singleton events each have probability $q(1-q)$. Discard their other-output errors and the other nonnegative events. Together with $a_1a_2\ge AD$ this gives
$$
\frac{3E}{q}\ \ge\
(1-A)^2+I(1-D)^2+2rAD-O_{I,r}(\sqrt q)
=:f_r(A,D)-O_{I,r}(\sqrt q).
$$
Conversely, every $(A,D)\in[0,1]^2$ is realized by weights $(\sqrt A,-\sqrt D)$ with both biases zero. Singleton events now have exactly the two displayed own-coordinate errors and zero other-coordinate errors. At the origin the risk is zero, while on the square-uniform event it is bounded uniformly and its probability is $q^2$. The upper limit is therefore bounded by $\min f_r$. The lower limit matches. Global minimizers exist for positive $q,r$: the column deletion argument of [O4](../MAIS-O4/ATTAINMENT-AND-PLANAR-JUMPS.md) also works with positive row importances since it reduces the deleted coordinate's own risk and does not increase any other.

## The two-dimensional minimization

For $r<\min(1,I)$, the Hessian of $f_r$ is positive definite. Solving its two linear normal equations gives the displayed unique interior minimizer and value. At $r_0=\min(1,I)$ with $I\ne1$ the Hessian is still positive definite, and the solution is best pure storage. At $I=r=1$, $f_1=(1-A-D)^2+1$ and the limiting minimizers form $A+D=1$. Increasing $r$ adds the nonnegative term $2(r-r_0)AD$ and leaves pure storage feasible; thus the minimum above $r_0$ is $\min(1,I)$. At $I=r=1$ this leading-order segment alone does not determine the finite-$q$ optimizer.

For $0<r<r_0$, any sequence of global minimizers has $(A,D)$ converging to the unique interior solution, by compactness of the square and the matching limits. Both limit coordinates are strictly below one, so eventually $A=a_1$ and $D=a_2$. The discarded nonnegative terms must contribute $o(q)$ apart from the uniform lower-bound error. More explicitly, each singleton own risk is bounded below by its limiting unshifted value up to $o(1)$; a fixed negative bias would exceed that value by a fixed positive amount, since $0<a_i<1$ in the limit, the target has uniform positive mass on an interval, and the prediction is then strictly smaller there. This applies also to biases tending to minus infinity. The all-zero atom excludes positive biases bounded away from zero. Both biases therefore tend to zero. A same-sign pair would incur a further strictly positive limiting *conditional* error on a singleton in the non-target row, whose prediction tends to $\sqrt{AD}\,x$. This contradicts the matching lower and upper limits. Opposite signs follow for all sufficiently small $q$.

## Threshold and relation to prior work

The ChengXinbu unweighted variance inequality [in MAIS #37](https://github.com/Math-for-AI-Safety/MAIS/issues/37) and weighting by $\min(1,I)$ imply $\lambda_{\rm pure}\le B$. At any $\lambda>B$ the extra positive coefficient of the interference energy forces every minimizer to be pure. Since $3v/q=1-3q/4$, fixed $r>r_0$ eventually lies strictly above this tail (in fact also $r=r_0$ for every $q>0$). Below $r_0$ the strictly convex interior minimum is strictly below either pure value. Hence for each such fixed $r$ and sufficiently small $q$ the best pure value is beaten at $\lambda=rq/3$. Taking $r\uparrow r_0$ yields the limit. The selection at $r=r_0$ for the specifically scaled finite model is pure by the strict variance bound, even when the leading polynomial has a continuum of minimizers. The transition layer immediately below this scale, its next-order shift, and the global surface away from $S=1$ remain open.

The independent-mixture regime retains one-active inputs at order $q$ and two-active inputs at order $q^2$. Compare Elhage et al.'s [original model and appended two-feature analysis](https://transformer-circuits.pub/2022/toy_model/index.html), Chen et al.'s [axis-sampled model](https://arxiv.org/abs/2310.06301), and the [local stability and finite bounds](PROOF.md). The calculation here concerns the joint limit of the freely biased global population objective with interference regularization. AI derived this argument; no human proof review, end-to-end formalization, or exhaustive literature priority is claimed.
