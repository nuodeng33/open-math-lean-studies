# The exact high-sparsity branch at the five-line packing cap

Set $q=1-S$, $h=\cos(\pi/5)=(1+\sqrt5)/4$, and $d=\cos(2\pi/5)=h-1/2$. For some $q_0,\varepsilon>0$, if $0<q<q_0$ and $h\le c\le h+\varepsilon$, every global optimizer for $P_{5,2,1-q}(c)$ stores five columns forming a regular pentagon, with equal lengths and equal biases. The finite-$q$ frontier is constant in $c$ on this interval. Its value is specified by a scalar stationary equation in §4, and
$$
P_{5,2,1-q}(h)=\kappa_5 q+O(q^2),
\qquad
\kappa_5=0.07912813537\ldots .
$$
The formula identifying $\kappa_5$ uses the unique root of a quartic in $(0,d)$. Left of $h$, at most four nonzero columns are feasible, so the left limit is at least $q/3-q^2/4$. The [interior four-column branch](FOUR-LINE-ENDPOINT.md) gives the exact left-hand value at high sparsity and certifies the leading jump coefficient.

This is scoped to the constrained frontier in [MAIS-O4](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O4.md). The [MAIS-O40 submission in issue #33](https://github.com/Math-for-AI-Safety/MAIS/issues/33) states a stronger unconstrained pentagon classification at high sparsity. It uses a global angular comparison of pair energies. The argument below starts with equality in the projective packing bound, uses a row-wise supporting inequality at that cap, and proves local stability to enlarging the cap. It gives an independent derivation of this part of the constrained value and does not assume the unconstrained classification.

## 1. Limiting reduction and the signs of the frame

For an arbitrary five-column frame let $a_i=\lVert W_i\rVert^2$. For a row with $a_i>0$, use bias $-a_i t_i$, and write a positive off-diagonal coefficient as $a_i u_{ij}$. The singleton row loss with nonpositive bias and $0\le t_i<1$ is
$$
\frac13-2 a_i C(t_i)+a_i^2 M_i,\qquad
C(t)=\frac{(1-t)^2(t+2)}6,\qquad
M_i=\frac{(1-t_i)^3+\sum_{j\ne i,\ u_{ij}>0}(u_{ij}-t_i)_+^3/u_{ij}}3 .
$$
This follows from the [unit-interval integration at the four-line cap](EXACT-FOUR-LINE-CAP.md#2-the-acute-pair). Allowing an arbitrary row slope in this expression gives improvement $C(t_i)^2/M_i$ over $1/3$. When its two positive ratios are equal to $u$, this improvement is
$$
F_2(u,t)=\frac{4-3t^2-t^3}{12\left(1+2(u-t)_+^3/[u(1-t)^3]\right)}.
$$
Put $I_2(u)=\max_{0\le t<1}F_2(u,t)$. In particular the regular pentagon with a common bias-to-length ratio $t$ and the minimizing common squared length has leading total loss $5(1/3-F_2(d,t))$. The rational bounds in the [sign verifier](verify_five_line_cap.py) give $5(1/3-I_2(d))<2/25$. Thus a fixed feasible pentagon gives a competitor of cost strictly below $(2/25)q$ for small $q$. A dropped column costs at least $q/3-q^2/4$, which forces all five columns to be present.

As $q\downarrow0$ with $c\to h$ from above, the pentagon remains feasible. The [own-row lower bound](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain) and the singleton support bounds give uniform upper and positive lower bounds on the lengths, uniformly bounded biases, and $(b_i)_+=O(\sqrt q)$. In detail, a slope going to infinity would cost asymptotically at least $1/3$ in that row after division by $q$. A bias below minus its own slope would have own-singleton cost $1/3$. A slope going to zero with a nonpositive limiting bias also costs asymptotically $1/3$. Any cluster point thus has five positive squared lengths and nonpositive biases. A singleton lower bound for sequences and feasibility of the fixed pentagon show the cluster points have total singleton cost at most $5(1/3-I_2(d))$. At cap $h$ all five projective gaps are $\pi/5$, by equality in the cyclic-gap packing bound.

Each adjacent projective pair has normalized inner product $+h$ or $-h$. If one had $+h$, at least one of its two rows would have positive ratio $u\ge h>4/5$. Even after deleting every other leakage in that row, its own plus one-leakage cost is bounded below by $1/3-I_1(4/5)>2/25$, where $I_1$ is the single-leakage improvement from the [four-line proof](EXACT-FOUR-LINE-CAP.md#2-the-acute-pair). The strict rational comparison is in the sign verifier. Hence all adjacent projective correlations are negative. The cyclic constraints on the orientations then determine them up to a common sign: equally spaced projective representatives have positive cosine on their ordinary successive gaps and negative cosine on the wrap pair. Alternating signs makes all five adjacent projective correlations negative, including the wrap pair. The two remaining neighbors of each column consequently have correlation $d$. These positive pairs form the cycle of the regular oriented pentagon.

### An explicit range for the oriented frame at the cap

For $0<q\le1/100$, every optimizer at $h$ has the regular oriented pentagon directions. The [third-jump estimate](ATTAINMENT-AND-PLANAR-JUMPS.md#an-explicit-third-packing-jump-through-q0173) already forces five nonzero columns and equally spaced projective lines in this range. To exclude a positive adjacent pair, choose its row with normalized positive ratio $u\ge h>4/5$. With a nonpositive bias, its own singleton and this partner singleton have combined conditional loss at least $1/3-I_1(4/5)>3/25$. The [exact verifier](exact_support_loss.py) checks the stricter rational bound using the four-line single-leakage comparison.

For the actual bias let $\delta$ be its positive part. Lowering the positive bias to zero can increase the own singleton loss by at most $\delta$, since the prediction changes by at most $\delta$ and the active target has mean $1/2$. It can only decrease the partner leakage. Hence these two supports and the empty input together cost at least
$$
qS^4(3/25-\delta)+S^5\delta^2\ge (3/25)qS^4-q^2S^3/4.
$$
The same verifier checks that an oriented regular pentagon with common squared length $7/5$ and bias $-29/100$ costs strictly less than this bound for $0<q\le1/100$. It uses the rational Gram approximation and loss error estimate from the third-jump proof. This excludes every positive adjacent pair, leaving the oriented frame above.

Using two edges strengthens the orientation theorem to $0<q\le3/50$. The product of the normalized correlation signs on the five cyclic projective edges is negative, independently of the oriented representatives. Thus if any such edge has positive correlation, at least two do. Select two positive edges and let $d_i$ be their degree at row $i$. Allocate half of the own singleton cost in each incident row to the edge, together with its whole partner leakage. The allocated cost in row $i$ for an edge of ratio $u$ is bounded below by $(1/3-I_2(u))/2$ at nonpositive bias, by the two-leakage formula below. This uses at most each row's own singleton loss since $d_i\le2$.

The ratios on the two ends of an edge have product $h^2>13/20$ and maximum at least $4/5$. The verifier uses monotonicity of $1/3-I_2(u)$ to bound the sum of the two costs over a rational partition of the larger ratio. For ratios of at least one, the best threshold is zero since the numerator decreases and the leakage ratio increases with the threshold. For smaller ratios, the verifier bounds the gain on a mesh of threshold intervals by the numerator at the left endpoint and the denominator at the right, using the opposite monotonicity of leakage below one. The resulting sum exceeds $7/25$ per edge before the factor $1/2$, so the two allocated edges have total singleton cost at least $7/25$.

Allowing positive biases subtracts at most $\sum_i d_i\delta_i/2$, where $\delta_i=(b_i)_+$. Completing squares with the empty-input penalties and using $\sum_i(d_i/2)^2\le3/2$ bounds the full loss from such an orientation below by $(7/25)qS^4-(3/8)q^2S^3$. The verifier checks that the oriented regular pentagon with squared length $5/4$ and bias $-6/25$ beats that bound on the whole interval, including the rational approximation error.

Keeping every positive edge and the supports on which positive partners occur together extends the orientation result to $0<q\le87/1000$. The comparison uses three nonregular sign graphs, all norm orderings, and two rational bounds on the loss of a nonregular orientation. [Finite-activation orientation comparison](PENTAGON-ORIENTATION.md)

## 2. A global length and bias comparison at the cap

Every limiting squared length is in $[1/2,3]$. For $a_i\le1/2$ the nonpositive-bias own singleton costs at least $(1-a_i)^2/3\ge 1/12$ because the prediction is at most $a_i x$. For $a_i\ge3$ the conditional own-row lower bound is at least $(a_i-1)^2/[3(a_i+1)^2]\ge1/12$. Both contradict the bound $2/25$. The own thresholds are less than one, since a threshold of at least one gives own risk $1/3$. Each positive ratio $u_{ij}=d\sqrt{a_j/a_i}$ therefore lies in $[1/8,19/25]$, using the exact bounds $d^2>6(1/8)^2$ and $6d^2<(19/25)^2$.

For a row's two positive neighbors, put $\bar u_i=(u_{ij}+u_{ik})/2$. The function $G_t(u)=(u-t)_+^3/u$ is convex in $u>0$: it vanishes up to $t$ and has second derivative $2-2t^3/u^3$ above $t$. Jensen's inequality and elimination of the free slope thus give a row gain at most $I_2(\bar u_i)$. For each positive edge $ij$ we have $u_{ij}+u_{ji}\ge2d$, with equality only when $a_i=a_j$. Summing over the five edges gives $\sum_i\bar u_i\ge5d$.

There is a strictly supporting affine bound on the needed ratio interval,
$$
I_2(u)\le I_2(d)+m(u-d),\qquad m=I_2'(d)<0,\qquad 1/8\le u\le19/25 .
$$
For verification, the unique maximizing threshold for each $0<u\le19/25$ is the zero in $(0,u)$ of
$$
N_2(u,t)=2(1-u)(u-t)^2(t+2)-t\{u(1-t)^3+2(u-t)^3\}.
$$
The derivative of $F_2(u,t)$ has this sign on $(0,u)$ and is negative on $(u,1)$. With $t=uw/(1+w)$, the coefficients of $(1+w)^4 N_2/u^2$, in order, are
$$
4(1-u),\quad 7-6u-4u^2,\quad(1-u)(1+2u),\quad -3(1-u)^2,\quad -(1-u)^3 .
$$
The first three are positive in the specified range and the last two are negative. Descartes' rule and the endpoint signs isolate the unique root. On $1/4\le u\le2/5$ this root has $3/5<t/u<7/10$, and the Hessian of $(u,w)\mapsto F_2(u,uw)$ is negative definite on that rectangle. The [rational Bernstein tests](verify_five_line_cap.py) check the two root bounds and the Hessian signs. Taking the maximum over the common threshold-ratio interval preserves strict concavity in $u$. Since the optimizer at $d$ is interior and its threshold curvature is strict, $I_2$ is differentiable there with $m=\partial_u F_2(d,t_*)<0$, where $t_*$ is that root. This proves the tangent bound on the central interval, with equality only at $d$.

For the two exterior intervals, the same script verifies the strict inequality against a rational lower bound on the tangent, using $t_*\in[0.2060600,0.2060601]$ and $m\in(-0.11447,-0.11445)$. The check partitions those intervals and bounds $I_2$ from above at each left endpoint by root bisection with outward bounds on the numerator and denominator. It compares that bound to the tangent lower bound at each right endpoint. This suffices because $I_2$ decreases in the ratio and the tangent decreases too. The root and slope brackets are rational inequalities with $d$ isolated by its quadratic equation.

It follows that $\sum_i I_2(\bar u_i)\le 5I_2(d)$, with equality requiring equal lengths on all edges. The pentagon cycle is connected, so equality forces equal squared length $A_*$, equal threshold $t_*$, and equal bias $-A_*t_*$, with
$$
A_*=\frac{3C(t_*)}{(1-t_*)^3+2(d-t_*)^3/d},\qquad
\kappa_5=5\bigl(1/3-F_2(d,t_*)\bigr).
$$
Both inequalities are attained by this pentagon. This proves uniqueness of the leading optimum at $h$ modulo relabeling and orthogonal transformation. Combined with compactness, it localizes all finite-sparsity optimizers to its neighborhood for sufficiently small $q$ and sufficiently small $c-h\ge0$.

## 3. Positive curvature including the angles

Use local coordinates of the five oriented gaps $\phi_e$ with sum $2\pi$, the five squared lengths $a_i$, and the five thresholds $t_i$. Write $\phi_*=2\pi/5$. These gaps are near $\phi_*$, so adjacent oriented columns have positive inner product and nonadjacent columns have negative inner product. Let $H$ be the singleton loss in these coordinates at $q=0$ after scaling the finite-$q$ loss by $1/q$. For each oriented positive edge $ij$, set
$$
\beta_{ij}=\arccos\!\left(\cos(\phi_{ij})\sqrt{a_j/a_i}\right),
\qquad
\bar\beta_i=\frac{\beta_{ij}+\beta_{ik}}2
$$
for the two neighbors $j,k$ of row $i$. The function $x\mapsto\arccos(e^x)$ is strictly concave for $x<0$. Therefore $\beta_{ij}+\beta_{ji}\le 2\phi_{ij}$ and $\sum_i\bar\beta_i\le2\pi$.

Near the limiting tuple, $\beta\mapsto G_t(\cos\beta)$ has strictly positive second derivative and $(\beta,t)\mapsto F_2(\cos\beta,t)$ has negative definite Hessian. The [local angular signs](verify_five_line_cap.py) verify these claims over a rectangle in $(\cos\beta,t)$ containing $(d,t_*)$. For the latter, the Hessian is obtained from the derivatives in $(u,t)$ by the rule $F_{\beta\beta}=(1-u^2)F_{uu}-uF_u$, $F_{\beta t}=-\sqrt{1-u^2}F_{ut}$. For the former, the second derivative is $(1-u^2)G_t''(u)-uG_t'(u)$, where $u>t$ locally. The indicated Hessian and scalar sign reduce to Bernstein positivity after the positive denominators are cleared.

Strict Jensen curvature for $G_t(\cos\beta)$ bounds the denominator gap from the two positive entries in row $i$ below by a positive multiple of $(\beta_{ij}-\beta_{ik})^2$. All denominators are uniformly bounded and all $C(t_i)$ are bounded away from zero in this neighborhood, so it bounds the row improvement below its equal-entry approximation by the same kind of quadratic deficit. The tangent inequality from the negative definite two-variable Hessian gives
$$
F_2(\cos\bar\beta_i,t_i)
\le F_2(d,t_*)+m_\beta(\bar\beta_i-\phi_*)
-\gamma\bigl((\bar\beta_i-\phi_*)^2+(t_i-t_*)^2\bigr)
$$
for some $\gamma>0$, with $m_\beta>0$ because the improvement decreases when the cross ratio increases. Summing absorbs the linear term by $\sum_i\bar\beta_i\le5\phi_*$.

Complete the square in the actual row slopes as in §1. The bound for $H-H_*$ is a positive constant times the sum of squared deviations of all ten $\beta_{ij}$ from $\phi_*$, all five thresholds from $t_*$, and all five quantities $a_i-C(t_i)/M_i$ from zero. These terms control every infinitesimal variation. In fact
$$
\delta\beta_{ij}
=\delta\phi_{ij}-\frac{d}{2\sin\phi_*}(\delta\log a_j-\delta\log a_i).
$$
If both oriented variations vanish on every edge, then each $\delta\phi_{ij}=0$ and all $\delta\log a_i$ agree. If also $\delta t_i=0$, then no $M_i$ or $C(t_i)$ changes in this direction, and the square remainders detect the common scale. This proves positive definiteness of the singleton Hessian on the gap-sum constraint, with the overall rotation already removed.

Consider positive $q$ in a fixed small convex neighborhood of this tuple. All five biases stay negative and each relevant cross coefficient stays away from zero. The empty-support term vanishes; the singleton terms carry weight $(1-q)^4$ after division by $q$. Multi-input terms have uniformly Lipschitz gradients by the [conditional own-coordinate argument](EXACT-FOUR-LINE-CAP.md#6-exact-evaluation-throughout-the-right-hand-interval) and their scaled weights are $O(q)$. Thus strict convexity holds for the scaled exact loss on this neighborhood for small $q$.

The feasible gap conditions locally are the linear inequalities $\phi_e+\phi_{e+1}\le\pi-\arccos c$: each consecutive two-gap sum is near $4\pi/5$, and its cosine is negative. The single gaps have absolute correlations strictly below the cap. The neighborhood can be chosen convex and invariant under cyclic relabeling. Hence the localized feasible set is convex and invariant too. Its unique finite-$q$ minimizer is fixed by the cyclic permutation, giving equal gaps, lengths and thresholds. This proves the asserted plateau through and to the right of the cap. The [global angular supporting bound](GLOBAL-PENTAGON-PLATEAU.md) extends this plateau to $c=1$ and gives the high-sparsity critical cap.

## 4. Single-equation evaluation

At the regular pentagon put
$$
U=X_0+d(X_1+X_2)-h(X_3+X_4),\qquad
C_q(t)=\mathbb E[X_0(U-t)_+],\qquad M_q(t)=\mathbb E[(U-t)_+^2].
$$
The $X_i$ are independent sparse-uniform variables with activation probability $q$. The symmetric output in the first row is $A(U-t)_+$. The minimizing squared length for fixed $t$ is $A=C_q(t)/M_q(t)$ near the limiting tuple, where both moments are positive. Consequently, throughout the stated plateau,
$$
P_{5,2,1-q}(c)
=5\left(\frac q3-\frac{C_q(t(q))^2}{M_q(t(q))}\right),
\qquad
2C_q'(t(q))M_q(t(q))-C_q(t(q))M_q'(t(q))=0 .
$$
Take the unique solution near $t_*$ for positive $q$. The exact moments are finite cube formulas obtained from [truncated powers at the four-line cap](EXACT-FOUR-LINE-CAP.md#4-exact-finite-sparsity-evaluation), now with five relevant inputs and bias $-t$. For $M_q$ use the output-square moment. For $C_q$ take half its derivative with respect to the coefficient on $X_0$, keeping $t$ fixed and then evaluating that coefficient at one. The cube vertices do not meet the limiting threshold, as verified by the rational bounds in the script. The moments are analytic locally and divisible by $q$ because the all-zero input gives zero. At $q=0$ the equation divided by $q^2$ has the simple zero $t_*$, by strict threshold curvature of $F_2(d,t)$. The analytic implicit function theorem gives the specified branch and the displayed $O(q^2)$ value expansion.

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_five_line_cap.py` from the repository root. This arithmetic replay proves the comparison and curvature signs used above. An independent Sol review rederived the signs, localization, angular curvature, gap constraints and the scalar stationarity argument, and separately ran the verifier. The compactness, strict-convexity and stationarity arguments are classical.
