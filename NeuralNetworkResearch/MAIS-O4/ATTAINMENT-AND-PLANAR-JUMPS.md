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

### A larger explicit activation range for the second jump

Let $\alpha$ be the smaller root of
$$
N(q)=942960674826681262q^2-3224161382709591795q+446609864783949300.
$$
For every $m\ge4$ and $0<q\le\alpha$, the frontier has a strict downward jump at $c_4=1/\sqrt2$, and $c^*\ge c_4$. In particular this holds for $0<q\le7/50$, since $\alpha\in(7/50,3/20)$ and $\alpha\simeq0.1446381662$.

Use the four columns $(6/5,0)$, $(0,1)$, $(-7/10,-7/10)$, and $(17/20,-17/20)$ with respective biases $-1/2,0,0,-1/2$. Their lines are equally spaced modulo $\pi$. Write $L_4(q)$ for the loss of the four stored rows. Each row is orthogonal to one of the other columns, so its loss depends on three input coordinates and is a polynomial of degree at most three in $q$. Exact support integration gives
$$
v-L_4(q)=\frac{qN(q)}{2956176350568000000}.
$$
The [exact support verifier](exact_support_loss.py) checks the identity at the four rational activations $0,1/3,2/3,1$. It also checks $N(7/50)>0>N(3/20)$ and $N'(3/20)<0$. Since $N''>0$, $N$ decreases throughout $[0,3/20]$ and is positive before $\alpha$, with $N(\alpha)=0$.

Padding the trial with $m-4$ dropped columns gives $P_{m,2,1-q}(c_4)\le (m-4)v+L_4(q)\le(m-3)v$. Below $c_4$, planar packing and monotonicity give $P_{m,2,1-q}(c)\ge(m-3)v+P_{3,2,1-q}(c_4)$. The last term is positive for every $0<q<1$. Indeed, an attained zero-loss fit would force all three squared lengths to be one and all biases to be zero by the singleton supports. The singleton leakage then forces every off-diagonal Gram entry to be nonpositive, and the pair supports force each such entry to be zero. Three unit columns with those entries cannot lie in the plane. This gives a strict gap even at $q=\alpha$.

### A conditional estimation bound and a wider jump interval

The same four-column trial proves a strict second jump for $0<q\le\beta$, where $\beta\simeq0.1562769474$ is the smaller root of
$$
224N(q)+9Dq(2-q),\qquad D=2956176350568000000.
$$
The extra interval comes from a lower bound on the three-column loss at $c_4$.

For independent uniforms $X,Y$ on $[0,1]$, the minimum squared error in predicting $X$ from $X+rY$ is its mean conditional variance
$$
g(r)=
\begin{cases}
r^2(2-r)/24,&0\le r\le1,\\
(2-1/r)/24,&r\ge1.
\end{cases}
$$
Indeed, given $X+rY=t$, the conditional law of $X$ is uniform on $[\max(0,t-r),\min(1,t)]$. Its interval length $\ell(t)$ gives variance $\ell(t)^2/12$ and density $\ell(t)/r$ for $t$. The two ramps and the constant middle interval give the displayed integral for $r>0$, and $r=0$ reveals $X$.

Consider any three nonzero columns feasible at $c_4$. For each pair with normalized absolute correlation $\rho$, condition on both inputs being active and reveal the third input. In either paired row the third input shifts the bias by a constant. Reflecting an interfering uniform input handles a negative Gram entry. The two normalized interference magnitudes $r,s$ satisfy $rs=\rho^2\le1/2$. Thus the two conditional errors sum to at least $g(r)+g(s)\ge2g(\rho)$, even allowing arbitrary predictions from each row's scalar score.

To see the last inequality assume $r\ge s$ and $\rho>0$, so $s=\rho^2/r$. For $r\le1$ the derivative of $24[g(r)+g(s)]$ in $\log r$ equals $\psi(r)-\psi(s)$ with $\psi(z)=z^2(4-3z)$. The function increases to $8/9$ and then decreases to $1$ at $z=1$. Since $s\le1/\sqrt2$ and $\psi(1/\sqrt2)<1$, the derivative is nonnegative. For $r\ge1$ the derivative is $1/r-\psi(s)\ge0$ because $rs\le1/2$, $s\le1/2$ and $rs^2(4-3s)\le1$. The case $\rho=0$ follows from nonnegativity.

The squared normalized correlations over the three pairs sum to at least $3/4$ by the rank-two trace bound on the normalized Gram matrix. Using $2g(\rho)=\rho^2(2-\rho)/12$ and $c_4<5/7$, the sum of pair lower bounds is strictly greater than $9/112$. Supports with exactly two active coordinates realize all three pair bounds with weight $q^2(1-q)$ per pair. On the support with all three active, conditioning on the remaining feature gives the same pair bounds, and each row is counted twice. That support contributes at least half the sum of the pair bounds, with weight $q^3$. If a column is zero, its loss alone is at least $v\ge q/12>(9/112)q^2(1-q/2)$. It follows, using attainment, that
$$
P_{3,2,1-q}(c_4)>\frac{9}{112}\,q^2(1-q/2).
$$
The sum of this lower bound and $v-L_4(q)$ has the sign of $224N(q)+9Dq(2-q)$. The polynomial is decreasing on $[0,157/1000]$ and its signs at $156/1000$ and $157/1000$ are positive and negative, respectively. These are rational comparisons. Therefore the trial beats the left limit for $0<q\le\beta$, including the root by strictness of the three-column bound.
