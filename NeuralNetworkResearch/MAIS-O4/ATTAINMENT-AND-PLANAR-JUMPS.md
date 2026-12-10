# Attainment at every coherence cap and three planar discontinuities

These candidate proofs concern the tied ReLU model in [A4, Problem 5.1](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A4/MAIS-A4.tex#L323). Write $q=1-S$, $u=q/2$, and $v=q/3-u^2$. The objective may include the ordered-pair interference penalty $E_\lambda=L+\lambda R$, with $\lambda\ge0$.

## 1. A common compact search domain

For fixed $m,n$ and $q>0$, set $K=16/(3q)$. For every cap $0\le c\le1$ and penalty $\lambda\ge0$, the infimum over the original parameters equals the minimum on

$$
\|W_i\|^2\le K,\qquad -mK\le b_i\le 1+mK.
$$

To see this, first condition row $i$ on the other features. Its own uniform input component gives $L_i\ge q\psi(a_i)$, where $a_i=\|W_i\|^2$ and

$$
\psi(a)=\inf_z\int_0^1 [x-(ax+z)_+]^2 dx
        =\frac{(a-1)^2}{3(a+1)^2}\quad(a\ge1).
$$

The scalar formula appears in [issue 37, §2.3](https://github.com/Math-for-AI-Safety/MAIS/issues/37). For completeness, a nonnegative intercept is minimized at zero when $a\ge1$, and an intercept below $-a$ costs $1/3$. For $z=-at$, $0\le t\le1$, split the integral at $t$. Its derivative is $a(1-t)[(a+1)t-(a-1)]$, so the integral attains its minimum at $t=(a-1)/(a+1)$. Substitution gives the formula. For $a\ge K$,

$$
\frac{(a-1)^2}{(a+1)^2}>1-\frac4{a+1}>1-\frac{3q}{4},
\qquad q\psi(a)>v.
$$

The exact conditional own-row bound over the full mixture, including at small lengths, is
$$
\inf_z\mathbb E[(X-(aX+z)_+)^2]=
\begin{cases}
(1-a)^2v,&0\le a\le1,\\
q(a-1)^2/[3(a+1)^2],&a\ge1 .
\end{cases}
$$
For $0\le a\le1$, the $a$-Lipschitz prediction has variance at most $a^2v$ by the independent-copy variance identity. The reverse triangle inequality for the centered variables gives the lower bound. The affine offset $z=(1-a)u$ attains it. For $a\ge1$ the best nonnegative bias is zero, while the active uniform minimum at $z=-a(a-1)/(a+1)$ also shuts the zero atom. This gives the second case. Conditioning on the other inputs gives this same lower bound for each row of the full model. In particular a sublevel $L\le U<v$ forces every squared length $a_i\ge1-\sqrt{U/v}>0$.

Delete column $i$ and give its output bias $u$. This costs $v$ on row $i$. For each remaining row $j$, condition its old squared error on $X_i=t$; the other input coordinates retain their product law. Pick a minimizer $t_j\in[0,1]$ of this continuous conditional risk, and add $\langle W_j,W_i\rangle t_j$ to its bias. The resulting row risk is at most the original average. The $t_j$ may differ because each output has its own bias. Deletion removes ordered penalty terms, and every surviving pair still obeys its cap. Consequently any column with $a_i\ge K$ can be deleted with strict improvement. Repeat at most $m$ times. All entries of the resulting Gram matrix have absolute value at most $K$. Raising any bias below $-mK$ to that value preserves the zero output. Lowering one above $1+mK$ to that value keeps the prediction at least $1$ while decreasing it. Neither change raises the loss.

The cap constraint is closed, including vanishing columns, since it is given by the squared polynomial pair inequalities. The compact restricted domain is nonempty and its objective continuous. This proves attainment even at $\lambda=0$. For near minimizers there is also a quantitative bound: deleting a single column proves $E_\lambda-\inf E_\lambda\ge q\psi(a_i)-v$ for $a_i\ge1$, with the infimum under the same cap. Thus, for any fixed gap strictly below $q^2/4$, the corresponding sublevel above the infimum has bounded weights. The row-wise deletion step extends the scalar estimate in issue 37 to arbitrary dimensions, caps and penalties.

**Right continuity and the exact meaning of $c^*$.** Given $c_k\downarrow c$, take compact-domain minimizers at $c_k$. A convergent subsequence has a feasible limit at $c$ by the closed inequalities. Continuity of the loss and monotonicity in the cap imply $P(c_k)\to P(c)$. In particular,

$$
c^*=\min\{\mu(W):(W,b)\in\operatorname{argmin}L\},\qquad
\{c:P(c)=P(1)\}=[c^*,1].
$$

Indeed attainment at a cap is equivalent to the existence of an unconstrained minimizer satisfying that cap whenever the values coincide. The set of such caps is closed by the same compactness argument. Right continuity and finite piecewise analyticity allow downward jumps from the left. In the earlier [semialgebraic integration argument](PROOF.md), when a preactivation vanishes identically on a support cube, integrate the zero-output branch once. On all other charts the common cutting hyperplane is null in the dimension of that support. The stronger requirement of analytic extension across the closed ends of each piece is unresolved.

## 2. All three support thresholds are genuine jumps for five planar features

For $r\ge2$ distinct lines in the plane, order their angles modulo $\pi$. The $r$ cyclic gaps sum to $\pi$, so two lines have angular separation at most $\pi/r$, giving coherence at least $c_r=\cos(\pi/r)$. Coincident lines give coherence one. Equally spaced lines give equality. In particular for any $m\ge r\ge3$,

$$
P_{m,2,S}(c)\ge(m-r+1)v\quad(c<c_r).
$$

More generally if $c_k\le c<c_{k+1}$, $2\le k<m$, then $P_{m,2,S}(c)=(m-k)v+P_{k,2,S}(c)$, with $P_{2,2,S}=0$. Any feasible matrix has at most $k$ nonzero columns. Remove $m-k$ zero columns, charging at least $v$ each. Conversely, append zero columns with mean biases to an optimum for $k$. This reduces the five-feature problem below $c_4$ to the two- and three-feature cases.

For $0<q\le1/10000$, $P_{5,2,S}$ has a strict downward jump at **each** of $c_3=1/2$, $c_4=1/\sqrt2$ and $c_5=(1+\sqrt5)/4$. For $m=3,4$ the same proof supplies the first one and first two jumps, respectively. The three-feature case follows from the [regular-simplex estimate](SIMPLEX-JUMPS.md). For $r=4,5$ store $r$ features with zero biases, and give the other features zero columns and mean biases. It suffices to bound the entire stored block's loss by less than $v$.

* **Four features.** Choose directions at $0,90,225,315$ degrees. Their lines mod $180$ are equally spaced. The only acute pair consists of the first and fourth directions, at angle $45$ degrees. Use squared length $2/3$ on that pair and $1$ on the other two.
* **Five features.** Choose the vertices of the unit regular pentagon, scaled to squared length $4/5$. Its five lines are equally spaced modulo $180$ degrees. Each vector has two positive inner products, each $(4/5)\cos(2\pi/5)$.

For Gram matrix $G$, the contribution from events with exactly one stored feature active is $qS^{r-1}C_r$, where

$$
C_r=\frac13\left[\sum_i(1-G_{ii})^2+\sum_{i\ne j}(G_{ij})_+^2\right].
$$

Each term follows by integrating the squared prediction error for a single input $t e_i$. Thus $C_4=2/9$ and $C_5=5[(1/5)^2+2(4/5)^2\cos^2(2\pi/5)]/3<41/135$, using $\cos(2\pi/5)=(\sqrt5-1)/4<1/3$. Every stored output lies in $[0,2]$ on the whole cube (sum the positive Gram entries in each row). The contribution from two or more stored features firing is at most $4r\binom r2 q^2\le200q^2$ by the union bound. The all-zero stored input contributes zero. Since

$$
\frac{41}{135}+\frac{200}{10000}
<\frac13-\frac1{40000}\le v/q,
$$

both constructions cost strictly less than $v$ on their complete stored block. This proves $P(c_r)<(m-r+1)v\le P(c_r^-)$. The calculation does not assume optimality of either frame within its cap.

**Relation to the previously submitted pentagon theorem.** [Issue 33](https://github.com/Math-for-AI-Safety/MAIS/issues/33) gives an AI-generated candidate classification of all unconstrained minimizers at $(5,2)$ as regular pentagons for sufficiently small, unspecified $q>0$. Combined with §1, that classification implies $c^*=\cos(\pi/5)$ in its high-sparsity interval. An [independent angular supporting bound](GLOBAL-PENTAGON-PLATEAU.md) now proves this implication and evaluates the whole plateau, with a nonexplicit sufficiently high sparsity interval. The three jump witnesses above have an explicit range and do not rely on that issue. The complete two requested frontiers, the endpoint-analytic extension, and $c^*$ for general parameters remain open here.
