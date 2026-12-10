# The regularized phase diagram of the two-feature ReLU model

**Abstract.** The smallest tied ReLU model can store two features with opposite weights of unequal magnitude. This occurs even when the features have equal importance. For every positive interference penalty, the global minimizers, their task losses, and all coexistence sets are given by a finite algebraic root rule. The critical penalty is the maximum of zero, an explicit quadratic-root expression at the pure configurations, and a finite list of stationary values. The stationary list also decides whether the interference jumps at the critical penalty.

## 1. The model and a rational example

Let $X,Y$ be independent with law $S\delta_0+q\,\mathrm{Unif}[0,1]$, where $q=1-S$ and $0<S<1$. Write $u_+=\max(u,0)$. A tied one-dimensional representation with weights $(w_1,w_2)$ and biases $(b_1,b_2)$ predicts
$$
\widehat X=(w_1^2 X+w_1w_2 Y+b_1)_+,\qquad
\widehat Y=(w_1w_2 X+w_2^2 Y+b_2)_+.
$$
For importance $I>0$ and penalty $\lambda>0$, the task loss, interference, and regularized energy are
$$
L=L_1+I L_2,\quad L_1=\mathbb E[(X-\widehat X)^2],\quad
L_2=\mathbb E[(Y-\widehat Y)^2],\qquad
R=2w_1^2w_2^2,\quad E_\lambda=L+\lambda R.
$$
This is MAIS-O51 [1](#references), based on the unregularized toy model of Elhage et al. [2](#references). Call a configuration **pure** when just one weight is nonzero and **mixed** when both are nonzero. A mixed configuration with opposite signs is **balanced** if its two magnitudes agree.

The mean and variance of a feature are $\mu=q/2$ and $v=q/3-\mu^2$. Let
$$
m=\min(1,I),\qquad J=\max(1,I),\qquad B=mv,\qquad
C=(1+I)q/3,\qquad K=C-B.
$$
The best pure configuration stores the feature of greater importance at unit magnitude with bias zero. Its other bias is $\mu$. Either axis is optimal among pure configurations at $I=1$. The energy is $B$, the variance cost of predicting the omitted feature by its mean. The zero predictor has energy $C$, and $K>0$.

Take $(I,S,\lambda)=(1/4,99/100,1/2400)$. In units of $q/3$, a mixed trial beats every pure or balanced configuration:
$$
\begin{array}{l|c}
\text{Class or trial} & 3E_\lambda/q\\ \hline
\text{Opposite weights of squared magnitudes }14/15,\ 8/15,\ \ b_1=b_2=0
  & \le 47/240\\
\text{Any mixed configuration of equal magnitudes} & \ge 397/1920\\
\text{Best pure configuration} & 397/1600 .
\end{array}
$$
For the trial, put $A=14/15$, $D=8/15$ and $r=3\lambda/q=1/8$. On single-feature inputs the absent feature is predicted by zero. On the two-uniform event each prediction lies between zero and its target. Thus the scaled energy is bounded by
$$
 (1-A)^2+I(1-D)^2+2rAD+q(1+I)=11/60+1/80.
$$
For the competing class set $x=\min(w_1^2,1)=\min(w_2^2,1)$. The conditional variance bound below gives a scaled energy of at least
$$
 \frac{397}{400}\min_{0\le x\le1}
       \left[\frac54(1-x)^2+\frac14 x^2\right]=\frac{397}{1920}.
$$
Both gaps are strict. The bounds vary continuously with the parameters, so this geometry persists in a neighborhood of the rational example. The sign theorem in the next section shows that all its global minimizers have opposite signs. The remaining question is how to identify the winning geometry and its loss throughout the parameter octant.

## 2. Variance, attainment, and the signs of the weights

### 2.1. A conditional variance bound

The conditional variance argument and its unweighted pure-storage bound appear in ChengXinbu's contribution to MAIS-O47 [3](#references).

Let $a=w_1^2$ and condition on $Y$. The output as a function of $X$ is nondecreasing and $a$-Lipschitz. If $a<1$, the residual increases by at least $(1-a)(x-x')$ whenever $x>x'$. The identity $\operatorname{Var}(Z)=\mathbb E[(Z-Z')^2]/2$ for independent copies therefore gives
$$
 L_1\ge v(1-a)_+^2,\qquad L_2\ge v(1-d)_+^2,\qquad d=w_2^2. \tag{1}
$$
For $a\ge1$ the right side in the first bound is zero. The second bound follows by interchanging the features.

A pure network on the first axis has constant second output. The unique optimal prediction for that row is $\mu>0$, which fixes $b_2=\mu$. Zero first-row risk forces $a=1,b_1=0$, by exact reconstruction on the full support of the uniform component. The other axis is treated by exchange. This also excludes the all-zero weight vector from the optimum because its task loss is at least $(1+I)v>B$.

There is a useful upper bound on any mixed-to-pure threshold. Write $A=\min(a,1)$ and $D=\min(d,1)$. From (1) and $R=2ad$,
$$
 E_B\ge B\big((1-A)^2+(1-D)^2+2ad\big)
       \ge B\big(1+(A+D-1)^2\big)\ge B. \tag{2}
$$
Equality in a mixed configuration would require $A+D=1$, so $a,d$ would lie strictly between zero and one. To see that the first bound in (1) is then strict, set $l=1-a$ and $g(X,Y)=X-(aX+cY+b_1)_+-l(X-\mu)$, with $c=w_1w_2$. For fixed $Y$, $g$ is nondecreasing in $X$. Consequently $\mathbb E[(X-\mu)g(X,Y)\mid Y]\ge0$, by subtracting $g(\mu,Y)$ inside the expectation. Expanding the squared residual gives $L_1\ge l^2v+\mathbb E[g^2]$. At the own-zero atom, $g(0,Y)=l\mu-(cY+b_1)_+$. This is nonzero on an open interval of $Y$ because $l\mu>0$ and $c\ne0$. The atom and the interval both have positive probability, so $\mathbb E[g^2]>0$. Only the best pure configurations attain equality in (2).

### 2.2. Attainment and uniform compactness

For fixed $I,S$, let $\lambda_j$ range in a closed positive interval and suppose $E_{\lambda_j}\le B+o(1)$. The cross magnitudes $c_j=|w_{1,j}w_{2,j}|$ are bounded by the penalty. If a squared weight diverged along a subsequence, the other squared weight would tend to zero. Suppose the first slope diverges. For any $\varepsilon>0$, the first row is eventually inactive on all $X\le1-\varepsilon$. In fact, any positive preactivation there would make the preactivation on $X\ge1-\varepsilon/2$ at least $a_j\varepsilon/2-c_j$, uniformly in $Y$. Its squared error on that event, of fixed positive probability, would be unbounded. Letting $\varepsilon$ tend to zero, the escaping row thus costs at least $q/3$ in the limit inferior. The other row costs at least $v$ by (1). The weighted sum of these lower bounds strictly exceeds $B$ whichever row escapes.

The weights are consequently bounded. The atom $(X,Y)=(0,0)$ bounds positive biases. A bias tending to negative infinity would eventually give an entirely inactive row, whose weighted loss, $q/3$ or $Iq/3$, exceeds $B$. Both biases are bounded. Continuity of the loss on bounded sets follows by integration over the compact support. A minimizing sequence at a fixed positive penalty therefore has a convergent subsequence, and every limit is a minimizer. We will also use the same bounds as the penalty varies near a positive threshold.

### 2.3. The mixed signs are opposite

For an own slope $a>0$, define the one-feature risk
$$
 F_a(z)=\mathbb E[(X-(aX+z)_+)^2].
$$
Its derivative follows by integrating $2((aX+z)_+-X)\mathbf 1_{aX+z>0}$ over the active part of the uniform component and adding the atom:
$$
 F'_a(z)=
 \begin{cases}
 0 & z\le-a,\\
 q(1-u)\big[a-1-(a+1)u\big],\quad u=-z/a & -a<z<0,\\
 2z+q(a-1) & z\ge0.
 \end{cases} \tag{3}
$$
This derivative is continuous. The risk is constant up to $-a$, strictly decreases from $-a$ to its minimum at $\xi_a$, and strictly increases after $\xi_a$, where
$$
 \xi_a=
 \begin{cases}
 (1-a)\mu & a\le1,\\
 -a(a-1)/(a+1) & a>1.
 \end{cases}
$$
On $(-a,0)$ the second derivative is $2q[1+(a+1)z/a^2]$. It jumps from $2q$ to $2$ at zero, hence $F'_a$ is convex on $[-a,\infty)$ and $F''_a$ is nonnegative almost everywhere to the right of $\xi_a$.

At cross coefficient $+c$ or $-c$, with $c>0$, the row risks at bias $b$ are
$$
 J_+(b)=S F_a(b)+\frac q c\int_b^{b+c}F_a(z)\,dz,\qquad
 J_-(b)=S F_a(b)+\frac q c\int_{b-c}^{b}F_a(z)\,dz .
$$
Both have bias minima. They grow to infinity as $b\to+\infty$, and at the completely inactive end they are constant at $q/3$. An interval whose right endpoint lies just above $-a$ gives a strictly smaller cost.

**Row comparison.** At any minimizing bias $b$ of $J_+$, some bias of $J_-$ achieves at most $J_+(b)$, strictly less if $b<0$. To prove this, write $F=F_a$ and $\Delta=F(b+c)-F(b)$. Stationarity gives $SF'(b)+q\Delta/c=0$.

- If $\Delta<0$, use bias $b+c$ for $J_-$. It has the same integral and smaller atom cost.
- If $\Delta=0$, then $b$ lies on the left plateau since $b=\xi_a$ would give unequal endpoint values. The interval is not entirely inactive, so $b+c>\xi_a$ and $F'(b+c)>0$. Reversing the interval preserves the value, and $J_-'(b+c)=S F'(b+c)>0$ gives strict improvement by moving its right endpoint left.
- If $\Delta>0$, then $-a<b<\xi_a$. There is $r\in(\xi_a,b+c)$ with $F(r)=F(b)$. The trapezoid bound for the convex derivative on $[b,r]$ gives $F'(b)+F'(r)\ge0$, strictly if $b<0$ by strict convexity on a subinterval. For $x\ge0$, the sum $F'(r+x)+F'(b-x)$ is nondecreasing. While $b-x>-a$ this follows from the monotonicity of $F''$ on $(-a,\infty)$, and thereafter it follows from $F'(b-x)=0$ and the monotonicity of $F'$ to the right of $\xi_a$. Integration gives $F(r+x)\ge F(b-x)$, strictly for $x>0$ if $b<0$. The intervals $[r-c,r]$ and $[b,b+c]$ share $[b,r]$. Their remaining pieces have length $b+c-r$ and the first has no larger integral by this inequality. The atoms have equal cost.

At a hypothetical positive-cross mixed optimum each bias minimizes its row. Flipping a weight and choosing the biases by the row comparison strictly improves the total energy if either original bias is negative. When both biases are nonnegative, a positive-cross predictor is affine throughout the square. With $G=ww^{\mathsf T}$ for the weight column $w$, the unweighted loss of this affine predictor is at least $v\|\mathrm{Id}-G\|_F^2\ge v$, since $G$ annihilates a unit vector and the feature covariance is $v\,\mathrm{Id}$. Its weighted loss is at least $B$. Adding its positive penalty rules out global optimality. This proves the sign theorem.

For fixed $a,c>0$, the negative-cross row also has a unique optimal bias. Its derivative is
$$
 J_-'(b)=S F_a'(b)+\frac q c\big(F_a(b)-F_a(b-c)\big).
$$
It is negative on $(-a,\xi_a]$ and positive on $[\xi_a+c,\infty)$. On $(\xi_a,\xi_a+c)$ the derivative is strictly increasing, since $F'_a(b)>0$, $F'_a(b-c)\le0$ and $F'_a$ is nondecreasing to the right of $\xi_a$. The unique zero there is the optimal bias, including when it occurs at a clipping boundary.

### 2.4. Balance requires equal importance

At a balanced mixed optimum the own slopes are $s>0$ and the cross coefficient is $-s$. The two bias problems agree up to the importance factor, so their minimizing biases agree. Write $H=(sX-sY+b)_+$, $A_0=\{sX-sY+b>0\}$ and $e=H-X$. Vary the own slopes as $s e^u,s e^{-u}$ at fixed cross coefficient and biases. The derivative at zero is
$$
 2s(1-I)\mathbb E[eX\,\mathbf 1_{A_0}].
$$
The switching line has measure zero wherever the target is drawn uniformly and the nuisance is fixed. When the target is zero the slope variation has no effect. This justifies differentiation even at a clipping boundary. If $I\ne1$, stationarity forces the expectation to vanish. Now scale both weights by $\sqrt{\rho}$ and both biases by $\rho$ for $\rho>0$. The outputs scale by $\rho$ and the penalty by $\rho^2$. At $\rho=1$ the energy derivative is
$$
 2(1+I)\mathbb E[eH]+4\lambda s^2
 =2(1+I)\mathbb E[e^2\mathbf 1_{A_0}]+4\lambda s^2>0,
$$
where the vanishing expectation was used in the equality. Decreasing $\rho$ improves the energy, a contradiction. Consequently balance can win only at $I=1$.

## 3. The polynomials for mixed configurations

Use $t=|w_2/w_1|>0$, $s=w_1^2>0$, $h=b_1/s$ and $k=b_2/(st)$. The opposite-sign predictions are $sH$ and $stH_2$ with
$$
 H=(X-tY+h)_+,\qquad H_2=(tY-X+k)_+.
$$
Set $M=\mathbb E[XH]+It\,\mathbb E[YH_2]$ and $D_0=\mathbb E[H^2]+It^2\mathbb E[H_2^2]$. Then
$$
 E_\lambda=C-2sM+s^2(D_0+2\lambda t^2).
$$
A configuration with $E_\lambda\le B$ must have $M>0$ because $C>B$. On each ray with $M>0$, minimizing the quadratic over $s>0$ gives scale $M/(D_0+2\lambda t^2)$ and gain $M^2/(D_0+2\lambda t^2)$ relative to $C$.

The two moments for a row with own coefficient $a>0$, cross coefficient $g<0$ and bias $b$ are $T=\mathbb E[(aX+gY+b)_+^2]$ and $U=\mathbb E[X(aX+gY+b)_+]$. Use the corner levels
$$
 \ell_0=b,\qquad \ell_1=b+a,\qquad \ell_2=b+g,\qquad \ell_3=b+a+g.
$$
For a fixed choice of active corners write $p_i^{(j)}=\ell_i^j$ at active corners and $p_i^{(j)}=0$ elsewhere. Form the following polynomials:
$$
\begin{aligned}
 T_{\mathrm n}={}&12agS^2 p_0^{(2)}
 +4Sq\big[g(p_1^{(3)}-p_0^{(3)})+a(p_2^{(3)}-p_0^{(3)})\big]\\
 &+q^2\big(p_3^{(4)}-p_1^{(4)}-p_2^{(4)}+p_0^{(4)}\big),\\
 U_{\mathrm n}={}&a\partial_a T_{\mathrm n}-T_{\mathrm n}.
\end{aligned} \tag{4}
$$
Here the derivative is at fixed $g,b$ before substituting the row coefficients. The four pieces in the distribution, namely the origin, both uniform edges, and the uniform square, give $T=T_{\mathrm n}/(12ag)$ by integrating powers of the positive part. Differentiating $T$ at fixed $g,b$ gives $2U$, hence $U=U_{\mathrm n}/(24a^2g)$. A level equal to zero may be marked either way.

The chamber conditions are as follows. If $a+g\ge0$, the descending order of levels has indices $(1,3,0,2)$. If $a+g\le0$, it has indices $(1,0,3,2)$. Mark the first $j$ levels active for $j\in\{1,2,3,4\}$. The last marked level must be nonnegative and the next, if present, nonpositive. Use $(a,g,b)=(1,-t,h)$ in the first row and $(t,-1,k)$ in the second. Combine the two row choices for each of $t\le1$ and $t\ge1$, giving $2\cdot4\cdot4=32$ chamber pairs. Impose the common conditions $t>0,\ h>-1,\ k>-t$. The last two inequalities exclude dead rows, which individually cost more than $B$. Closed clipping conditions keep all boundaries between these chambers, including $t=1$.

For each chamber pair use the row polynomials after substitution to set
$$
 P=-(U_{{\mathrm n},1}+I U_{{\mathrm n},2}),\qquad
 Q=-2(T_{{\mathrm n},1}+I t^2T_{{\mathrm n},2}). \tag{5}
$$
The denominators in (4) give $P=24tM$ and $Q=24tD_0$. The respective degrees in $t,h,k$ are at most four and six. The mixed energy gain at the optimal scale is
$$
 G_\lambda=\frac{N_\lambda}{D_\lambda},
 \qquad N_\lambda=P^2,\qquad D_\lambda=24t(Q+48\lambda t^3). \tag{6}
$$

The two formulas in (4) are continuously differentiable on $a>0,g<0$. They use positive-part powers of degree at least two. At a zero level both the value and the first derivative vanish, whichever polynomial branch is used. The denominators are nonzero on the chart, so replacing a clipped power with its sign-consistent polynomial preserves both the value and the ambient derivative, including at $t=1$. In particular, the stationarity equations apply at the clipping boundaries.

## 4. The phase sets and their evaluation

Fix a chamber and polynomials $N,D$. Define the stationary-value condition $\mathcal A_{N,D}(z;t,h,k)$ by the chamber guards, $P>0$, $D>0$, and
$$
 N-zD=0,\qquad
 \partial_t N-z\partial_t D=0,\qquad
 \partial_h N-z\partial_h D=0,\qquad
 \partial_k N-z\partial_k D=0. \tag{7}
$$
Write $\mathcal G_\sigma(z)$ for the disjunction over the 32 chambers of the existence of real $t,h,k$ satisfying $\mathcal A_{N_\lambda,D_\lambda}(z;t,h,k)$ and $t\,\sigma\,1$, for $\sigma\in\{<,=,>\}$. Define $\mathcal G(z)$ as their union. These predicates depend on $I,S,\lambda$.

**Phase theorem.** Let $Z$ be the greatest element of the finite set
$$
 \{K\}\ \cup\ \{z\ge K:\mathcal G(z)\}. \tag{8}
$$
The least energy is $C-Z$. The five geometry membership conditions are as follows.

| Geometry | Condition |
|:---|:---|
| Pure on feature 1 | $Z=K$ and $I\le 1$ |
| Pure on feature 2 | $Z=K$ and $I\ge 1$ |
| Opposite signs, $\lvert w_2\rvert<\lvert w_1\rvert$ | $\mathcal G_<(Z)$ |
| Opposite signs, $\lvert w_2\rvert=\lvert w_1\rvert$ | $\mathcal G_=(Z)$ |
| Opposite signs, $\lvert w_2\rvert>\lvert w_1\rvert$ | $\mathcal G_>(Z)$ |

The conditions are simultaneous. In particular, a pure/mixed tie keeps both geometries. The mixed minimizers are obtained from every solution of (7) with $z=Z$ by
$$
\begin{gathered}
 s=\frac{P}{Q+48\lambda t^3},\qquad
 (w_1,w_2)=\pm(\sqrt{s},-t\sqrt{s}),\qquad
 (b_1,b_2)=(sh,stk),\\
 R=2s^2t^2,\qquad L=C-Z-2\lambda s^2t^2 .
\end{gathered} \tag{9}
$$
The overall sign gives the same predictor. The pure minimizers and their task loss $B$ were specified in Section 2.1.

To prove the theorem, attainment and the sign result reduce any mixed minimizer to the coordinates of Section 3. Its scale minimizes the quadratic there. Its gain (6) is at least $K$, and the differentiability established above gives (7). Conversely a retained root is the gain of a feasible mixed network at the positive scale in (9). It cannot exceed the globally largest gain. The available pure gain is $K$. Thus (8) recovers the true gain, and (9) gives precisely the mixed minimizers.

For an algebraic description directly in parameter space, the two pure conditions are
$$
 (I\le1)\ \wedge\ \neg\exists z\,[z>K\wedge\mathcal G(z)],
 \qquad
 (I\ge1)\ \wedge\ \neg\exists z\,[z>K\wedge\mathcal G(z)].
$$
The condition for each mixed geometry $\sigma$ is
$$
 \exists z\,\big[z\ge K\ \wedge\ \mathcal G_\sigma(z)\
              \wedge\ \neg\exists x\,(x>z\wedge\mathcal G(x))\big]. \tag{10}
$$
These are fixed finite real-algebraic predicates in the input parameters, with $m$ and $J$ interpreted on the two sides of $I=1$. For any specified collection of geometries, conjoin its membership conditions with the negations of the others. This gives the exact region with precisely that collection, including ties and empty regions. The description uses root and sign tests and does not require an expanded list of connected parameter cells.

### 4.1. Why the value lists are finite

Fix the inputs and one chamber. Over their coefficient field, take the ideal generated by the four equations in (7) and $wD-1$, where $w$ is an auxiliary variable. The inverse equation enforces $D\ne0$. For each minimal prime over the ideal, pass to the fraction field of the corresponding integral domain and differentiate over the coefficient field. Since $N=zD$ and the three partial equations hold,
$$
 D\,dz=dN-z\,dD=0 .
$$
Thus $z$ is algebraic over the coefficient field. A transcendental $z$ could be included in a transcendence basis, whose differentials remain free after the separable algebraic extension in characteristic zero. There are finitely many minimal primes. For each one, select a nonzero univariate polynomial that annihilates its image of $z$. The product of these polynomials, evaluated at the value variable, lies in the intersection of the minimal primes. This intersection is the radical of the original ideal, so a power of the product belongs to its elimination ideal. Every solution has its value among the roots of this nonzero polynomial, including when the set of spatial stationary points has positive dimension.

To evaluate a list, compute a lexicographic Gröbner basis of the specialized equations with $w,t,h,k$ eliminated before $z$. Isolate the common real roots of its nonzero univariate members, then retain a root only if the original equations and their real guards are feasible at that value. For real-algebraic input, sign-invariant cylindrical algebraic decomposition [4](#references) performs this feasibility test. It also yields a description of the solution sets used in (9) if they are needed. Over arbitrary real inputs the formulas define the phase sets via ordered-field signs and roots. Specializing first handles degenerate or nonisolated spatial stationary sets. Their stationary values are still finite by the preceding argument.


## 5. The disappearance of mixed storage

### 5.1. The local endpoint at a pure configuration

Place the feature of importance $J$ on the first axis for this calculation, so the other importance is $m$ and the pure energy is $B=mv$. Perturb $(w_1,w_2,b_1,b_2)=(1,0,0,\mu)$ by $(\alpha,\tau,\beta,\gamma)$ and let $d_0$ be the norm of the perturbation. The second row remains active everywhere for small $d_0$. Its output is $\mu+\gamma+(1+\alpha)\tau X+\tau^2Y$. Independence gives its risk as
$$
 v[(1-\tau^2)^2+(1+\alpha)^2\tau^2]
 +[\gamma+\mu\tau^2+\mu(1+\alpha)\tau]^2 .
$$
The first preactivation is $X+2\alpha X+\tau Y+\beta+O(d_0^2)$ uniformly. Replacing it by its linear approximation changes squared error by $O(d_0^3)$, using ReLU Lipschitzness and the $O(d_0)$ residual. On the own-uniform component clipping can affect the quadratic error only when $X=O(d_0)$, a set of probability $O(d_0)$. At the own-zero atom the positive part remains in the quadratic term. Including the penalty, the energy change up to a uniform $O(d_0^3)$ is
$$
\begin{aligned}
 &J\mathbb E\big[(2\alpha X+\tau Y+\beta)^2\mathbf 1_{X>0}
                 +(\tau Y+\beta)_+^2\mathbf 1_{X=0}\big]\\
 &\hspace{2em}+(2\lambda-B)\tau^2+m(\gamma+\mu\tau)^2 .
\end{aligned} \tag{11}
$$

The formal proof uses an exact bound for the same clipping step. Conditional on $Y$, write $a=w_1^2$ and $u=w_1w_2Y+b_1$. For $a>0$ and $u\ge-a$, clipping on the uniform target interval changes the affine squared-error integral by $-(a+1)(-u)_+^3/(3a^2)$. The own-zero atom contributes its exact positive-part square. This identity gives a uniform bound on the correction as the nuisance offset goes to zero.

When $\tau>0$, put $\beta=-\tau x$. Minimizing (11) over $\alpha,\gamma$ reduces the first-row term divided by $J\tau^2$ to
$$
 H_+(x)=qv+\frac q4(x-\mu)^2+S\mathbb E[(Y-x)_+^2].
$$
The factor $1/4$ comes from minimizing a linear fit to a constant on $[0,1]$: with $U$ uniform on $[0,1]$, the minimum of $\mathbb E[(2aU+b)^2]$ over $a$ is $b^2/4$. For $\tau<0$, put $\beta=|\tau|x$, giving
$$
 H_-(x)=qv+\frac q4(x-\mu)^2+S\mathbb E[(x-Y)_+^2].
$$
Both functions are strictly convex due to their quadratic terms. On $0\le x\le1$ the final terms are $Sq(1-x)^3/3$ and $S^2x^2+Sqx^3/3$, respectively. The positive-branch minimum is at $x=1/2$, with value $q(4+10S-9S^2)/48$. The negative-branch minimum is at the unique root $x_0\in(0,q/2)$ of
$$
 Sqx_0^2+(q/2+2S^2)x_0-q^2/4=0. \tag{12}
$$
Indeed the derivative has opposite signs at zero and $q/2$. The negative minimum is strictly smaller for every $S$. For $S\le1/2$, subtracting the negative trial value at $x=1/2-S$ from the positive minimum gives $S^3(3-2S-4S^2)/12>0$. For $S\ge1/2$ the negative trial at $x=0$ gives the difference $q(8S-3)/48>0$.

Define
$$
 H_* = qv+\frac q4(x_0-\mu)^2+S^2x_0^2+\frac{Sq}{3}x_0^3,\qquad
 \ell=\frac{B-JH_*}{2}. \tag{13}
$$
The smallest quadratic coefficient at fixed nonzero $\tau$, divided by $\tau^2$, is $2(\lambda-\ell)$. When $\tau=0$ the form is strictly positive on every nonzero remaining direction, by the uniform component of $X$ and the positive bias weight $m$. The full directional quadratic is continuous and homogeneous of degree two under positive scaling. For $\lambda>\ell$ it is positive on the unit sphere, hence (11) proves strict local minimality at each best pure point. If $\lambda<\ell$ a negative-cross direction strictly improves it. The conclusion also holds after a joint flip of the two weights and, at equal importance, a swap of the axes.

### 5.2. The critical surface and threshold coexistence

For a mixed ray, equating the profiled gain to $K$ gives its tie penalty
$$
 T_c=\frac{M^2/K-D_0}{2t^2}
     =\frac{N_c}{D_c},\qquad
 N_c=P^2-24KtQ,\qquad D_c=1152Kt^4. \tag{14}
$$
The ray beats pure at positive penalties below $T_c$. Define $\mathcal U(u)$ to hold if $u>0$ and some chamber admits a real solution of $\mathcal A_{N_c,D_c}(u;t,h,k)$ from (7). This gives a finite set of positive stationary values by Section 4.1.

**Critical surface theorem.** The exact critical penalty for all mixed storage is
$$
 \boxed{\displaystyle
 \Lambda(I,S)=\max\big(\{0,\ell\}\ \cup\ \{u:\mathcal U(u)\}\big).} \tag{15}
$$
For $0<\lambda<\Lambda$, every minimizer is mixed. For $\lambda>\Lambda$, only best pure configurations minimize. At a positive $\Lambda$ the best pure configurations minimize, and there is a mixed tie exactly if $\mathcal U(\Lambda)$ holds. The literal balanced phase is selected separately by (10).

For a parameter-space predicate, the graph at $u$ is given by
$$
 (u\ge0)\ \wedge\ (u\ge\ell)\
 \wedge\ \neg\exists x\,[x>u\wedge\mathcal U(x)]\
 \wedge\ [u=0\ \vee\ u=\ell\ \vee\ \mathcal U(u)]. \tag{16}
$$
In this expression $\ell$ has the polynomial definition (12)–(13) with the indicated root guard. The positive-threshold tie set is (16) together with $\mathcal U(u)$, and the positive-threshold pure-only set is (16) together with $u>0$ and $\neg\mathcal U(u)$.

**Proof.** Temporarily let $\Lambda$ be the supremum of positive penalties for which some configuration strictly beats $B$, with value zero when the set is empty. Inequality (2) gives $\Lambda\le B$. The set of strict improvements is downward closed and open in the positive line, by the affine dependence on penalty of each configuration. At positive penalties below $\Lambda$ a minimizer therefore exists and is mixed. At a positive $\Lambda$, pure minimizes by openness. Any mixed tie at a penalty strictly above $\Lambda$ would strictly beat pure at a slightly smaller penalty still above $\Lambda$, since its $R>0$. This proves the strict-penalty assertions.

At positive $T_c$, the moment $M$ is positive because $M\ge0$, $D_0\ge0$, and $K>0$. Every value in $\mathcal U$ is at most $\Lambda$, because (14) gives a mixed tie on its ray at that value and a strict improvement at slightly smaller positive penalties. Equation (11) similarly gives $\Lambda\ge\ell$ when $\ell>0$. To prove the opposite inequality in (15), assume $\Lambda>0$ and choose global minimizers at penalties increasing to $\Lambda$ from below. Uniform compactness from Section 2.2 gives a subsequential limit with energy $B$ at $\Lambda$. There are two possibilities.

If its weights are mixed, they have opposite signs. Its ray has $T_c=\Lambda$. Every positive ray value $T_c$ is at most $\Lambda$, again by the strict improvement just below that value. Thus the ray at the limit maximizes $T_c$ in the open domain $t>0,\ h>-1,\ k>-t$. It is an ambient stationary point by the differentiability of the moments, including at the chamber boundaries. This gives $\mathcal U(\Lambda)$.

If the limit is pure and $\Lambda>\max(0,\ell)$, choose a positive $\lambda_0$ strictly between these bounds. Every best pure point is a strict local minimum at $\lambda_0$ by (11). In a fixed neighborhood of such a point every other configuration has energy greater than $B$ at $\lambda_0$, and the same strict inequality holds at every larger penalty by $R\ge0$. The convergent mixed sequence contradicts this exclusion. A pure limit therefore requires $\Lambda=\ell>0$. Both cases give (15), and the mixed case also proves stationarity of every positive-threshold mixed tie. Conversely a retained stationary value equal to $\Lambda$ gives a mixed tie by (14).

The strict ceiling $\Lambda<B$ also follows directly from the variance argument. If $\Lambda=B$, the compactness argument gives a pure tie by the strict form of (2). Its dropped row has bias $\mu>0$ and remains active on the whole input square in a neighborhood. There its affine risk adds a term of at least $Bc^2$ to the weighted clipped-variance bound (1), where $c=w_1w_2$. At $\lambda=B/2$ the penalty contributes the other $Bc^2$, so the calculation in (2) still gives $E_{B/2}\ge B$ throughout the neighborhood. The convergent improving sequence has $\lambda>B/2$ eventually, a contradiction.

### 5.3. The order of the transition

Fix $I,S$ with $\Lambda>0$ and write $V(\lambda)=\min E_\lambda$. Let $R_{\max}$ be the largest interference among the compact set of global minimizers at $\Lambda$. A threshold minimizer with that interference gives $V(\Lambda-\varepsilon)\le B-\varepsilon R_{\max}$. A minimizer $\theta_\varepsilon$ at $\Lambda-\varepsilon$ has $E_\Lambda(\theta_\varepsilon)\ge B$. Thus
$$
 R_{\max}\le \frac{B-V(\Lambda-\varepsilon)}{\varepsilon}
           \le R(\theta_\varepsilon).
$$
Compactness puts every accumulation point of $\theta_\varepsilon$ among the threshold minimizers. Consequently $R(\theta_\varepsilon)\to R_{\max}$ for every choice of minimizers, and
$$
 V'_-(\Lambda)=R_{\max},\qquad V'_+(\Lambda)=0 .
$$
If $\mathcal U(\Lambda)$ holds, then $R_{\max}>0$, and there is a positive jump in interference across the surface. If it fails, then $\Lambda=\ell>0$, $R_{\max}=0$, and all limiting configurations from below are best pure. These are finite algebraic tests for the two transition types.


## 6. Explicit regions of the diagram

### 6.1. A pure region at small relative importance

Let $\min(I,1/I)\le q^2/(64v)$. Then $\Lambda=0$. To see this, exchange labels and divide the objective by $I$ if necessary, so $I\le q^2/(64v)\le3/16$. A configuration of energy at most $Iv$ has $a=w_1^2\ge1-\sqrt{I}>1/2$ by (1). Let $d=w_2^2$ and $c=\sqrt{ad}$. On the two-uniform event, fix the first feature at $x$. The preactivation as the nuisance varies is uniform on an interval of width $c$. The best possible row error if its interval can be placed independently for each $x$ is
$$
 g_c(x)=
 \begin{cases}
 c^2/12 & c\le2x,\\
 x^2-4x^3/(3c) & c\ge2x .
 \end{cases}
$$
For a fully active interval, this follows by centering it at $x$ when feasible. For a partly active interval with upper endpoint $z\in[0,c]$, the error is $x^2+(z^3/3-xz^2)/c$, minimized at $z=\min(2x,c)$. A dead interval costs $x^2$. These cases give the formula and show that $g_c(x)$ is nondecreasing in $c$. For $0<c\le2$, integrating in $x$ gives $\int_0^1 g_c(x)\,dx=c^2/12-c^3/48$.

If $c\ge1$ then the first row alone costs at least $q^2/16>Iv$. For $0<c<1$ it costs at least $q^2c^2/16$. The second row has $L_2\ge v(1-2d)$ by (1), so a mixed configuration costs at least
$$
 Iv+d(q^2a/16-2Iv)>Iv.
$$
Thus the best pure configuration is the only minimizing geometry at every positive penalty throughout this region.

### 6.2. Symmetry breaking at equal importance

For $I=1$, consider $w=(2,-1)/\sqrt5$ and $b=(3\mu/5,6\mu/5)$. Before clipping, the network projects orthogonally onto the line of direction $w$ through the data mean. The total affine error is $v$ by isotropic covariance. Clipping decreases the error wherever an output is negative. On the two-uniform event, the first preactivation is $\xi=(4x-d)/5$, where $d=2y-3q/2$. For $y>3q/4$ it is negative over $0<x<d/4$. The error reduction integrates to
$$
 \int_0^{d/4}(\xi^2-2x\xi)\,dx=\frac{3d^3}{400},\qquad
 \Delta(q)=q^2\int_{3q/4}^1\frac{3d^3}{400}\,dy
          =\frac{3q^2(2-3q/2)^4}{3200}.
$$
The trial energy is at most $v-\Delta(q)+8\lambda/25$. This gives $\Lambda(1,S)\ge25\Delta(q)/8>0$ for every interior sparsity.

A balanced opposite-sign network on the two-uniform event predicts both coordinates from $Z=X-Y$. The conditional means are $(1+Z)/2,(1-Z)/2$, because the conditional law is uniform on its line segment. The minimum summed error among all functions of $Z$ is $1/12$: the sum of the feature variances is $1/6$ and the sum of the conditional-mean variances is $\operatorname{Var}(Z)/2=1/12$. Thus any balanced opposite-sign network costs at least $q^2/12$. The trial is strictly better than that and better than pure whenever
$$
 qS/3+8\lambda/25<\Delta(q),
$$
using $v-q^2/12=qS/3$. For instance, $S=1/10000,\ \lambda=1/32768$ satisfy the inequality already with $3q^2/51200$ on its right, which is a lower bound on $\Delta(q)$. Every optimum at this rational point has unequal magnitudes. The two tilt signs in the phase theorem both occur there, because swapping equally important features preserves the energy and maps $t$ to $1/t$.

### 6.3. Explicit first-order slices

At $I=1$, (13) yields $\ell\le Sv/2$. Thus the projection trial in Section 6.2 gives a first-order transition whenever $Sv/2<25\Delta(q)/8$. This holds for $0<S\le1/400$, since $v\le1/9$ and $3(399/400)^2/16384>1/7200$.

For $I=1$ and $2/3\le S<1$, a different trial also gives $\Lambda>Sv/2$. Use equal squared magnitudes $a>0$, opposite signs, both biases zero, and penalty $\lambda=Sv/2$. The singleton and two-uniform contributions give
$$
 E_\lambda(a)=\frac{2qS}{3}(1-a)^2+
                \frac{q^2}{6}(a^2-3a+4)+Sv\,a^2 .
$$
For the square term, integrate $(x-a(x-y))^2+y^2$ on $0\le y<x\le1$ and double it. Write $E_\lambda(a)=A a^2+B_1a+C_1$. Here $A>0$, $B_1<0$, and substitution gives
$$
 4A(C_1-v)-B_1^2
   =-\frac{(1-S)^2}{36}(9S^3+25S^2-13S-5)<0 .
$$
The cubic has value $1/9$ at $2/3$ and positive derivative throughout the slice. The quadratic trial's positive minimizer therefore beats $v$ at $Sv/2$. The strict improvement persists slightly above that penalty, which proves $\Lambda>\ell$ and hence a positive jump by Sections 5.2–5.3.

The two bounds give a certified slice of the phase diagram. At $I=1$ and $2/3\le S<1$, Section 6.3 gives $Sv/2<\Lambda$, and Section 2.1 excludes a mixed tie at $\lambda=v$. Since the transition on this slice is first-order, $\Lambda<v$.

**Figure 1.** [Certified phase bounds for $I=1$, $2/3\le S<1$](certified-phase-slice.pdf). The hatched band contains the first-order transition. Equations (14)–(16) determine its location within that band.

## Reproducibility

The accompanying [geometry checker](verify_global_structure.py) checks the rational witnesses using exact arithmetic and compares the corner moments to polygon quadrature. The [stationary-value checker](verify_stationary_selector.py) verifies the chamber identities, the local threshold calculation and the high-sparsity trial polynomial. The algebraic predicates and completeness proofs above specify the full real-parameter partition. The computations check particular identities and witnesses, and the connected cells of a parameter-space decomposition have not been enumerated.

The [Lean sign theorem](../Formal/MAISO51Sign.lean) applies to actual mixed global minimizers. Lean verifies the [clipped moments](../Formal/MAISO51Moments.lean), [clipping boundaries and stationarity](../Formal/MAISO51Candidates.lean), and [attainment for the physical objective](../Formal/MAISO51Attainment.lean). The [local risk module](../Formal/MAISO51PureLocal.lean) bounds the cubic clipping correction uniformly, proves strict local minimality above the pure endpoint, and constructs an improving perturbation below it. The [threshold module](../Formal/MAISO51Threshold.lean) proves the global maximum formula (15), the strict ceiling $\Lambda<B$, the mixed coexistence root test, and convergence of the left secants. The [finite values module](../Formal/MAISO51FiniteValues.lean) proves finiteness of the guarded lists and existence of rational isolating intervals.

The [candidate elimination module](../Formal/MAISO51CandidateElimination.lean) also verifies an exact finite-root rule. It removes the three chart coordinates and filters the roots of the resulting sign polynomials to recover both guarded lists. The largest gain characterizes the physical minimizers. The local quadratic and the cutoff list give the threshold throughout the interior parameter range, and membership in that list at a positive threshold detects mixed coexistence. The Lean rule uses Mathlib's classical real-root sets. Section 4.1 gives a separate evaluation recipe for real-algebraic inputs, and the [reproduction guide](../O45-O51-REPRODUCTION.md) lists the verified declarations and replay commands.

#### AI assistance

OpenAI Codex assisted with mathematical exploration, drafting, and development of the verification code. The named author is responsible for the manuscript.

## References

1. Math for AI Safety. *MAIS-O51: The regularized phase diagram of the smallest model*. [Problem statement](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O51.md).
2. N. Elhage et al. *Toy Models of Superposition*. Transformer Circuits Thread, 2022. [arXiv:2209.10652](https://arxiv.org/abs/2209.10652).
3. ChengXinbu. *MAIS-O47, part (2): An elementary candidate solution via strong regularization*. MAIS issue 37, 2026. [Discussion and proof](https://github.com/Math-for-AI-Safety/MAIS/issues/37).
4. S. Basu, R. Pollack, and M.-F. Roy. *Algorithms in Real Algebraic Geometry*, second edition. Springer, 2006. [doi:10.1007/3-540-33099-2](https://doi.org/10.1007/3-540-33099-2).
