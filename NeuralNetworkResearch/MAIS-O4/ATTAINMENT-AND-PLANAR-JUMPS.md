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

### A sparse-pair estimation bound

The same trial gives a strict second jump for all $0<q\le\gamma$, where $\gamma$ is the root in $(190/1000,191/1000)$ of
$$
2000(1+q)N(q)+93Dq(8-11q+5q^2).
$$
This interval uses the uncertainty between the singleton and two-active supports when estimating a coordinate from a row score.

Let $X,Y$ be independent sparse-uniform inputs with activation $p\in(0,1)$ and set $s=1-p$. The minimum squared error for estimating $X$ from $X\pm rY$ is at least $p^2(1+3s)g(r)$ for either sign and all $r\ge0$, with $g$ as above. The case $r=0$ is immediate. For $r>0$, let $t$ be the observed score. On the two-active support the conditional interval of $X$ has length $\ell$ and density weight $W=p^2\ell/r$. Its conditional variance contributes $W\ell^2/12$ to the unnormalized error density. An available singleton contributes a point at an endpoint of that interval, with density weight $A=ps$ or $A=ps/r$. In either case $A/W\ge s/p$ since $\ell\le\min(1,r)$. The between-component contribution from these two supports is at least
$$
\frac{AW}{A+W}\frac{\ell^2}{4}\ \ge\ W s\frac{\ell^2}{4}.
$$
Any other support can only increase the minimum unnormalized error. The zero-support atom has target zero.

For the negative sign a singleton is available over the full interval of two-active scores, except at endpoints of measure zero. For the positive sign there are two singleton endpoints on $0<t<\min(1,r)$. Write $a=A/W$ and $b=B/W$ for their normalized weights. The between-component error there is
$$
W\ell^2\frac{ab+(a+b)/4}{a+b+1}.
$$
The ratio increases in each weight and at $a=b=s/p$ it equals $s/(2p)\ge s/2$. On the positive-sign tail $\max(1,r)<t<1+r$, neither singleton is available. The integral of $\ell^3$ on that tail equals its integral on $0<t<\min(1,r)$, since the respective lengths are $1+r-t$ and $t$. The double contribution at the two-singleton end thus covers the missing contribution at the other end. In both signs the integrated between-component error is at least $3s$ times the two-active conditional variance. The variance integral from the preceding section is $p^2g(r)$, proving the bound.

Apply the sparse-pair bound at $p=2q/(1+q)$ and weight it by $w=(1-q)(1+q)^2/4$ for each pair of rows. The two-active weight $wp^2$ is $q^2(1-q)$, the weight of that pair's support with the third input absent. The singleton weight $wp(1-p)$ is $q(1-q)^2/2$. Thus the two pair estimates involving any one row use at most its original singleton weight. Their combined empty-support weight is $2w(1-p)^2=(1-q)^3/2$, also within its original weight. Every row can therefore be counted by adding the three weighted pair estimates, with the all-active support still available. On that support, revealing the remaining input as above gives at least half the sum of the two-active conditional variance bounds.

For the three nonzero columns at $c_4$, the sum of $g(r)+g(s)$ over the row pairs is at least $\sum_{i<j}2g(\rho_{ij})$. Here $\rho_{ij}$ is the absolute normalized correlation. If the product of the signed off-diagonals is negative, the [three-feature pair optimization](THREE-FEATURE-HIGH-SPARSITY.md#2-exact-optimization-of-the-pair-coefficient) gives $\sum_{i<j}2g(\rho_{ij})\ge A(c_4)/4>93/1000$, using the envelope $A$ of that note. The last inequality follows by bounding $t_{c_4}$ between $38268/100000$ and $38269/100000$ in the formula for $F$, and comparing with $3/8$. If the product is nonnegative, the normalized Gram determinant forces $\sum_{i<j}\rho_{ij}^2\ge1$. Then $\sum_{i<j}2g(\rho_{ij})\ge(2-c_4)/12>93/1000$.

For $0<q\le27/100$ these estimates imply
$$
P_{3,2,1-q}(c_4)>
\frac{93}{1000}\,q^2\left[(1-q)\frac{4-2q}{1+q}+\frac q2\right].
$$
If a column is zero, its loss $v\ge q(1/3-27/400)$ on this interval already exceeds the right side, whose bracket is at most $9/2$. The strict bound for an attained optimum follows in either case. Adding $v-L_4(q)$ and clearing the positive denominator gives the cubic above. Its derivative is negative from zero to $191/1000$ and its endpoint signs at $190/1000$ and $191/1000$ are positive and negative. The trial is therefore strictly better than the left limit up to and including $\gamma$.

### A second rational trial covering activation through $269/1000$

Use the four columns $(43/50,0)$, $(0,103/100)$, $(-73/100,-73/100)$ and $(61/100,-61/100)$, with respective biases $-1/25,3/100,3/100,-1/25$. They have the same four equally spaced projective lines. Let $L'_4(q)$ be their loss. Each row ignores its orthogonal partner, so $L'_4$ has degree at most three. The [exact support verifier](exact_support_loss.py) evaluates it at four rational points and checks that every Bernstein coefficient of
$$
(1+q)\bigl(v-L'_4(q)\bigr)+\frac{93}{2000}q^2(8-11q+5q^2)
$$
is positive on $[9/50,269/1000]$. The sparse-pair estimation bound therefore puts this trial strictly below the left limit on that whole interval. Its overlap with $(0,\gamma]$ proves a strict second packing jump, and $c^*\ge1/\sqrt2$, for every $m\ge4$ and every $0<q\le269/1000$. Every optimizer at $c_4$ then uses all four allowed lines, so its projective gaps are all $\pi/4$.

## An explicit third packing jump through \(q=0.173\)

For every \(m\ge5\) and \(0<q\le0.173\), there is a strict jump at the five-line cap \(h=\cos(\pi/5)\). Consider a pair in any four-line fit satisfying this cap. Its normalized ratios \(r,s\) satisfy \(rs=k=\rho^2\le h^2<2/3\), where \(\rho\) is the absolute correlation. At fixed \(k>0\), the sum \(g(r)+g(s)\) is minimized at \(r=s=\rho\). Indeed, for \(s=k/r\le r\le1\), the derivative in \(\log r\) of \(24(g(r)+g(s))\) is
\[
(r-s)\bigl[4(r+s)-3(r+s)^2+3k\bigr].
\]
With \(t=r+s\), the bracket is nonnegative for \(t\le4/3\). For \(t>4/3\), use \(t\le1+k\) from \((1-r)(1-s)\ge0\). The bracket decreases up to \(t=1+k\), where it equals \(1+k-3k^2\ge1-k>0\). For \(r\ge1\), multiplying the derivative by \(r\) gives \(1-ks(4-3s)\ge1-4k/3>0\). The case \(k=0\) has the same lower bound by nonnegativity. Thus \(g(r)+g(s)\ge\rho^2(2-\rho)/12\). [Lean derivative comparison](../Formal/MAISO4RowEfficiency.lean)

At this cap the four cyclic projective gaps \(\delta_i\) are in \([\pi/5,2\pi/5]\). In half-angle tangent coordinates \(t_i=\tan(\delta_i/2)\), the fourth tangent is
\[
t_4=\frac{1-t_1t_2-t_1t_3-t_2t_3}{t_1+t_2+t_3-t_1t_2t_3}.
\]
The interval replay over the first three tangent coordinates bounds the six correlations using the four adjacent gaps and the two sums \(\delta_1+\delta_2,\delta_2+\delta_3\). Monotonicity of \(x^2(2-x)\) for \(0\le x\le1\) bounds the pair sum. The replay checks 15,401 cells and gives \(\sum_{i<j}\rho_{ij}^2(2-\rho_{ij})>63/25\). Hence the sum of the pair estimation bounds is greater than \(21/100\). [Four-line geometry replay](verify_four_line_pair_floor.cjs)

Write $S=1-q$. Use the sparse-pair bound with $p=3q/(1+2q)$ and weight $w=S^2(1+2q)^2/9$ per pair. Its two-active weight is $q^2S^2$. The singleton weight $qS^3/3$ fits the three pairs incident to each row, and the empty weight per incident pair is $S^4/9$. On supports of size $k\ge3$, reveal the active inputs outside each pair to apply the two-uniform estimation bound. Each row is counted $k-1$ times. Each pair has two three-active supersets and one four-active superset, giving it weights $q^3S$ and $q^4/3$ after division. Consequently
$$
P_{4,2,S}(h)\ge B_4(q)
=\frac{21}{100}\left[q^2 S^2(1+3S/(1+2q))+q^3S+q^4/3\right].
$$
If there is a dropped column, its loss also implies this bound. The verifier checks \(B_4(q)<v\) for \(0<q\le0.173\).

Use the oriented regular pentagon with common squared length $9/8$ and bias $-33/200$. Let $L_5(q)$ be its loss. The [exact support verifier](exact_support_loss.py) uses the rational bracket $2236067/10^6<\sqrt5<2236068/10^6$ and substitutes its upper endpoint in the Gram matrix for the loss calculation. Each off-diagonal entry changes by at most $\varepsilon=10^{-6}$ and the diagonal stays fixed. Both predictions are in $[0,3]$ on the input cube. The absolute row loss change is at most six times the prediction change, which is bounded by $\varepsilon$ times the sum of the four partner inputs. Summing and taking expectations bounds the total loss difference by $60\varepsilon q$.

The rationalized loss is a polynomial in \(q\) of degree at most five with zero constant term. The verifier checks a positive Bernstein lower bound on \((1+2q)(v+B_4(q)-L_5(q))/q\) over \([0,0.173]\) after allowing the loss error \(60\varepsilon q\). Below \(h\), packing and monotonicity give the bound \((m-4)v+P_{4,2,S}(h)\). At \(h\) the pentagon and \(m-5\) dropped features give \((m-5)v+L_5(q)\), strictly below that bound. Every optimizer at \(h\) thus uses five lines with all projective gaps equal to \(\pi/5\).

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_four_line_pair_floor.cjs
python -B NeuralNetworkResearch/MAIS-O4/exact_support_loss.py
~~~

## A dimension-independent lower bound from the sparse pairs

Suppose a tied model has $r\ge2$ nonzero columns with absolute normalized correlations $\rho_{ij}$. On the active rows its loss is bounded below by
$$
\left[\frac{q(1-S^{r-1})}{r-1}+\frac{3q^2 S^{r-1}}{1+(r-2)q}\right]
\sum_{i<j}\bigl[g(u_{ij})+g(u_{ji})\bigr],
\qquad u_{ij}u_{ji}=\rho_{ij}^2,
$$
where $u_{ij}$ is the absolute cross coefficient divided by the own squared length. The dropped rows add at least $(m-r)v$.

Apply the sparse-pair lower bound with activation $p=(r-1)q/[1+(r-2)q]$ and weight $q^2S^{r-2}/p^2$ per pair. This allocates $q^2S^{r-2}$ to its two-active support and $qS^{r-1}/(r-1)$ to either singleton. At most $r-1$ allocations use the same singleton in a row and the paired empty weights likewise fit the empty support. On a support of size $k\ge3$, reveal the remaining inputs in each pair, then divide the sum of its pairwise conditional bounds by $k-1$. Each row appears $k-1$ times. The contribution per pair from the two-uniform conditional variance over all support sizes is
$$
q^2\sum_{j=0}^{r-2}\binom{r-2}{j}\frac{q^j S^{r-2-j}}{j+1}
=q^2\int_0^1(S+qt)^{r-2}\,dt
=\frac{q(1-S^{r-1})}{r-1}.
$$
The between-support variance in the sparse-pair allocation adds $3q^2S^{r-1}/[1+(r-2)q]$, giving the displayed bound.

For arbitrary $0\le\rho\le1$ and $us=\rho^2$, the sharp ratio bound for the function $g$ is
$$
g(u)+g(s)\ge\frac{25}{324}\rho^2.
$$
If both ratios are at most one, the bound $g(u)+g(s)\ge\rho^2/12$ follows as above. Otherwise write $z=1/u\in(0,1]$ and $k=\rho^2>0$. The ratio of $24[g(u)+g(s)]$ to $k$ is $(2-z)/k+2kz^2-k^2z^3$. It is decreasing in $k$ on $(0,1]$: multiplying its derivative by $k^2$ gives $-(2-z)+2(kz)^2(1-kz)<0$. At $k=1$ it has minimum $50/27$ at $z=1/3$, proving the bound. The case $\rho=0$ follows from nonnegativity. At any cap at most $\sqrt{2/3}$, the stronger $\rho^2/12$ bound from the third-cap argument applies to every pair.

Combining either pair bound with $\sum_{i<j}\rho_{ij}^2\ge\max(0,r(r-n)/(2n))$ gives a lower bound in terms of $(q,r,n)$. It applies independently of the rank-two packing geometry.

### Unrestricted support of at least five columns

For every \(m\ge5\) and \(0<q\le79/500=0.158\), every unrestricted planar optimum stores at least five columns. Hence \(c^*(m,2,1-q)\ge\cos(\pi/5)\) throughout this interval.

For four stored columns of rank at most two, the arbitrary-cap pair bound gives \(\sum_{i<j}[g(u_{ij})+g(u_{ji})]\ge25/162\). With four inputs, the support weights thus give an unrestricted loss at least
\[
B_4^{\rm unc}(q)=\frac{25}{162}
\left[q^2S^2(1+3S/(1+2q))+q^3S+q^4/3\right].
\]
The same lower bound holds when a column is dropped, using \(B_4^{\rm unc}(q)<B_4(q)<v\) from the five-line comparison. The rationally bounded pentagon trial from that comparison satisfies \(L_5(q)<v+B_4^{\rm unc}(q)\) by the additional Bernstein check in [exact_support_loss.py](exact_support_loss.py). Padding with mean predictions shows that any unrestricted fit with at most four nonzero columns loses to this trial. Projective packing then gives the coherence lower bound.
