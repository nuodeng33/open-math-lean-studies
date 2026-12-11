# Exact dense value at the planar four-line cap

Let $r=1/\sqrt2$ and $v(S)=q/3-q^2/4$, where $q=1-S$. At $S=0$ and cap $c=r$, the planar four-feature minimum is attained by four equally spaced projective lines with alternating squared lengths
$$
a=0.8331568794\ldots,\qquad b=0.1800497879\ldots .
$$
At fixed centered biases, all choices of column signs have the same dense loss. The exact value is specified by the unique algebraic root in Section 3 and lies in $(0.16639391579,0.16639391611)$. For sufficiently small positive $S$, the optimum continues analytically in the sign orbit with one positive adjacent pair. In the five-feature problem exactly four columns are stored and the fifth contributes $v(S)$. [Four-line packing geometry](EXACT-FOUR-LINE-CAP.md#1-limiting-optimization-over-four-lines)

The [right-hand comparison](DENSE-FOUR-LINE-RIGHT.md) gives a constant frontier immediately above this cap at $S=0$ and three analytic switches before the plateau for sufficiently small positive $S$.

## 1. Fixed geometry and scale localization

A model with at most three stored columns has dense loss above $1/6-272/10^6$, since one dropped output costs $1/12$ and the dense three-feature lower bound is above $1/12-272/10^6$. The explicit four-column trial is strictly below $1/6-272/10^6$. Hence a dense optimizer stores all four columns. The cap then forces equal projective gaps of $\pi/4$. The opposite pairs are orthogonal and every adjacent off magnitude is $\sqrt{a_i a_j/2}$ for squared lengths $a_i,a_j$. At $S=0$ each partner uniform can be reflected at fixed centered bias to absorb its sign. [Dense trial and three-feature lower bound](DENSE-SECOND-CAP.md)

Let $\tau=\sum_i a_i/2$. Write the cyclic squared lengths as
$$
a_1=\tau(\alpha+\delta_A),\quad a_3=\tau(\alpha-\delta_A),\qquad
a_2=\tau(1-\alpha+\delta_B),\quad a_4=\tau(1-\alpha-\delta_B),
$$
with $\alpha\ge1/2$ after cyclic relabeling. Each row's affine efficiency is $p_i=a_i/(a_i+c_i)$, where $c_i$ is the mean of the two neighboring squared lengths. Consequently
$$
p_{1,3}=\frac{\alpha\pm\delta_A}{1\pm\delta_A},\quad
p_{2,4}=\frac{1-\alpha\pm\delta_B}{1\pm\delta_B},\qquad
D=2-\sum_i p_i=2\left(\frac{(1-\alpha)\delta_A^2}{1-\delta_A^2}
+\frac{\alpha\delta_B^2}{1-\delta_B^2}\right).
$$
The affine loss in centered biases $e_i$ is
$$
L_{\mathrm{aff}}=\frac16+\frac{(\tau-1)^2+\tau^2(\delta_A^2+\delta_B^2)}6+\sum_i e_i^2.
$$
This follows from the eigenvalues $\tau\pm\tau\sqrt{\delta_A^2+\delta_B^2}$ of the planar covariance of the four column vectors.

At fixed normalized off coefficients, let $\Delta_i$ be the independently optimized rectified row gain above the affine gain $1/4+p_i/12$. Every competitive tied model must satisfy
$$
\sum_i\Delta_i-D/12>272/10^6.
$$
The verifier constructs a one-dimensional upper table for $\Delta$ in efficiency bins. A row with an off coefficient at least one uses the dense weak-own bound $6/10^6$. Otherwise the two off coefficients may be equalized at fixed squared sum, and the normalized centered intercept $\beta$ may be taken nonnegative for the independent optimum. For equal off coefficient $x=\sqrt{(1-p)/(2p)}$, the clipped square moment is $M=(x-\beta)_+^5/(60x^2)$. With $C_0=1/3+\beta/2$, $H_0=(\beta+1/2)^2+1/(12p)$ and $F_{\mathrm{aff}}=1/4+p/12$, the gain above the affine value is
$$
\frac{M(F_{\mathrm{aff}}+C_0)+M^2/4-(p/12)(\beta-x^2)^2}{H_0-M}.
$$
The table bounds this expression by interval subdivision in $\beta-x^2$ for $0\le\beta\le x$. Larger intercepts are affine and cannot exceed the affine gain. [Dense equalization and offset range](DENSE-FIRST-CAP.md#2-equalizing-the-two-off-coefficients) · [Weak-own bound](DENSE-SECOND-CAP.md#weak-own-coefficient)

The maximum table entry is below $0.000144$. Thus $D\le12(4\cdot0.000144-0.000272)$ is a valid starting bound. The verifier covers $(\alpha,D)$, bounds $\delta_A^2\le D/[2(1-\alpha)]$ and $\delta_B^2\le D/(2\alpha)$ per cell, and uses the resulting efficiency intervals in the gain comparison. It proves
$$
0.754<\alpha<0.879,\qquad D<0.000341,\qquad
|\delta_A|<0.038,\quad |\delta_B|<0.016.
$$
In particular the two strong efficiencies lie in $(0.744,0.884)$, and both weak efficiencies lie below $1/3$. The actual total gain deficit relative to the independent row profiles is therefore below $2\cdot0.000144+2\cdot0.000006-0.000272<0.00002826$. Each strong row's actual intercept gain is at least the affine gain minus this tolerance.

The strong rows have positive centered normalized intercepts. Indeed the table expression at $\beta=0$, for $1/4<x<0.42$, is strictly below the affine gain by more than this tolerance. The dense monotonicity excludes smaller intercepts too. The verifier applies the same tolerance to the interval expression for each strong row and excludes $\beta-x^2\le-0.06$. Since $e_i\le0$ at the optimizing bias,
$$
\frac{a_i}{p_i}
=\frac{1+2e_i}{1+2p_i(\beta_i-x_i^2)}
<\frac{1}{1-0.12\cdot0.884}<1.12 .
$$
Choose the larger strong row, for which $a_i/p_i=\tau(1+|\delta_A|)\ge\tau$. This proves $\tau<1.12$. A weak row has $a_i/\tau\le1-\alpha+0.016$ and adjacent off sum at most $\tau\sqrt{2\alpha(1-\alpha+0.016)}$. Both of these bounds decrease for $\alpha\ge0.754$. Their sum is strictly below one, using
$$
1.12\left(0.262+\sqrt{2\cdot0.754\cdot0.262}\right)<1.
$$
The mean-matched weak row is therefore strictly positive throughout the cube, and its bias derivative vanishes. By uniqueness of the fixed-row dense bias optimum it has $e_i=0$ and is affine. [Unique dense row bias](DENSE-TIED-PROFILE.md#1-unique-optimal-bias-for-a-fixed-row)

The exact weak row loss exceeds its independent affine minimum by $(a_i-p_i)^2/(12p_i)=p_i[\tau(1\pm\delta_B)-1]^2/12$. The two strong improvements alone bound the remaining deficit by $0.000016$. Applying this to the larger weak row if $\tau\ge1$ and to the smaller weak row if $\tau\le1$ yields $0.957<\tau<1.04$. Hence strong own lengths lie in $(0.68,0.955)$ and the weak mean length lies in $(0.115,0.256)$. The strong row normalized range $1/4<x<0.42$ and its gain tolerance allow the bias bound of Section 8 in [DENSE-TIED-PROFILE.md](DENSE-TIED-PROFILE.md), which only uses the equalized row gain for this step. It gives $|e_i|/(a_i+1)<1/400$, so $-0.005<e_i\le0$.

## 2. Strict opposite symmetry

First replace the two weak squared lengths by their common mean. The weak rows remain affine by the preceding bound and their summed loss decreases strictly if the lengths differ. For each strong row the normalized squared partner coefficients have unchanged sum and its centered intercept stays positive at fixed $a_i,e_i$. The extension of the own-coordinate saving integral is exact here because $(u+v)/2-\beta\le x<1$. The equalization of the off coefficients therefore increases the clipping saving while keeping its affine loss fixed. Thus at an optimum the weak lengths must agree.

With common weak squared length $b$, strong row loss at fixed $a,e$ is
$$
L(a,e;b)=\frac{(1-a)^2+ab}{12}+e^2
-\frac{a+1}{30a^3b}\left(\frac{a+\sqrt{2ab}-1}{2}-e\right)_+^5 .
$$
The reflected threshold is below both off coefficients and the own coefficient throughout the rectangular domain $a\in[0.68,0.955]$, $b\in[0.115,0.256]$, $e\in[-0.005,0]$. For the off threshold this uses $a<1+2e$. For the own threshold use $\sqrt{2ab}<0.7<a+1+2e$. The verifier checks that the Hessian in $(a,e)$ is positive definite on this rectangle at fixed $b$. The weak affine losses depend on the strong squared lengths only through their sum. Strict midpoint convexity in the two strong rows therefore forces equality of their lengths and centered biases. This proves the alternating reduction for every dense minimizer.

## 3. Exact algebraic value

In the alternating model let $a$ be the strong squared length, $b=2k^2a$ the weak one, $e$ the strong centered bias, and $\tau=a+b$. The strong normalized reflected threshold is
$$
B=\frac{1+2k-(1+2e)/a}{2}.
$$
The bounds above place $k$ in $(0.262,0.405)$ and $B$ in $(0.167,0.274)$, with $0<B<k$. Only the strong rows clip. Put $V=1+2k^2$, $C=1+2k-2B$, and $R=B^4/(12k^2)$. The bias derivative gives $e=-(a+1)R/2$, and $aC=1+2e$ gives $a=(1-R)/(C+R)$. Define
$$
a=\frac{1-R}{C+R},\qquad \tau=aV,\qquad A=\frac{1+2a}{1+a}.
$$
The remaining two stationarity equations, obtained in $k,\tau$ at fixed $e$, are
$$
\begin{aligned}
0&=5k(V-2kC)-4k^2 B A-2BV,\\
0&=(\tau-1)\tau-\frac{a(a+1)B^4}{10k^2}\left(BA+\frac{5C}{2}\right).
\end{aligned}
$$
Both are rational in $(k,B)$. The verifier encloses every zero in the stated domain in
$$
(k,B)\in(0.32871378,0.32871379)\times(0.23100269,0.23100270).
$$
The interval Jacobian multiplied by a rational approximate inverse differs from the identity in induced infinity norm by less than $0.01$ on that box. Integrating the Jacobian along a segment proves injectivity there. A zero exists because a global minimizer is attained and the preceding reduction places it in the smooth alternating chamber. Thus the unique root specifies the exact dense loss
$$
P_{4,2,0}(r)=\frac16+\frac{(\tau-1)^2}{6}+2e^2-\frac{a(a+1)B^5}{30k^2}.
$$

## 4. Continuation to positive sparsity

At $S=0$, the loss in centered biases and lengths is invariant under independent swaps of the opposite pairs. At the alternating optimizer this splits the Hessian into the symmetric and the two opposite-antisymmetric blocks. The strong antisymmetric block is positive definite by the fixed-$b$ Hessian estimate. The weak antisymmetric block has strictly positive affine curvature, and averaging the weak squared lengths minimizes the strong rows' loss with their own lengths and biases fixed. Thus the strong-row contribution to that block is positive semidefinite.

In the symmetric block, the common weak bias has strictly positive affine curvature. The other three coordinates can be taken as $(\tau,k,e)$. The bias equation, expressed in $(a,k,B)$, has derivative $2(C+R)>0$ in $a$. The other two equations after elimination have invertible Jacobian by Section 3, and differ from the corresponding first derivatives by nonzero smooth factors. The change of coordinates is invertible at $a>0$. Hence the symmetric Hessian is nonsingular. It is positive semidefinite at the minimizer and therefore positive definite. At the entire alternating tuple every strong-row cube vertex lies away from its hinge, since $0<B<k$ and $B<1$. The weak rows are strictly affine on the cube. These inequalities hold for every dense sign choice by the bias shift. The exact support loss is analytic near each tuple, so the implicit function theorem gives a unique local stationary branch in the eight length and centered-bias variables. [Exact support formula](EXACT-FOUR-LINE-CAP.md#4-exact-finite-sparsity-evaluation)

The common compact domain and the strict dense four-column advantage localize every optimizer at sufficiently small positive $S$ to the dense alternating tuples with four nonzero columns. There are two sign orbits, with one or three positive adjacent pairs, since the sign product around the four lines is negative. In the three-positive orbit, flip a column with two positive incident entries. This gives a tied one-positive Gram at the same lengths and line geometry. Hold the centered biases fixed. The weak rows remain affine, so their risk is invariant under the sign change since the centered partner inputs are independent and have equal variances. For a strong row at the dense tuple with $U=2k$, its hypothetical all-negative raw bias is $U-B\in(U-1,U)$, which is an open condition. Thus every affected strong row weakly improves by the centered sign comparison. At least one of them changes to an all-negative row, giving a strict improvement by the last-flip criterion. Indeed, if the flipped column is strong, both of its incident edges become negative. If it is weak, both neighboring strong rows are affected and the one remaining positive edge is incident to at most one of them. This excludes the three-positive orbit. [Centered sign comparison](SIGN-COMPARISON.md#consequence-for-simplex-sign-choices)

Cyclic relabeling and reflection identify all one-positive dense alternating tuples. The unique nearby stationary branches are therefore equivalent by those symmetries. This determines the four-feature minimum at $r$ for sufficiently small positive $S$ by continuation of the exact support objective with one positive pair. The fifth feature remains dropped and has optimal constant output $q/2$, proving $P_{5,2,S}(r)=v(S)+P_{4,2,S}(r)$ there.

## 5. Replay

~~~text
node NeuralNetworkResearch/MAIS-O4/verify_dense_four_line_cap.cjs
~~~

The verifier uses the repository's outward interval arithmetic for the row-profile bounds, the spectral and scale localization, strong-row midpoint convexity, and the alternating stationary system.
