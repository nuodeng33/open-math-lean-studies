# The high-sparsity five-feature planar frontier

Let $q=1-S$, $v=q/3-q^2/4$, $r=1/\sqrt2$ and $h=\cos(\pi/5)$. Write $c_{\mathrm{loc}}(q)$ for the [certified angular switch](LOCAL-FOUR-LINE-SWITCH.md) with $c_{\mathrm{loc}}(0)\simeq0.79828143$. For sufficiently small positive $q$, the five-feature planar frontier has the exact description
$$
P_{5,2,1-q}(c)=
\begin{cases}
2v+P_{3,2,1-q}(c), & 0\le c<r,\\
v+J_{\mathrm{sat}}(q,c), & r\le c\le c_{\mathrm{loc}}(q),\\
v+J_{\mathrm{int}}(q,c), & c_{\mathrm{loc}}(q)<c<h,\\
J_{\mathrm{pent}}(q), & h\le c\le1.
\end{cases}
$$
The three-feature term is the [uniform three-feature frontier](UNIFORM-THREE-FEATURE-FRONTIER.md). The fourth term is the [regular pentagon plateau](GLOBAL-PENTAGON-PLATEAU.md). The [interior continuation](FOUR-LINE-ENDPOINT.md) evaluates the third term and its left limit at $h$. This note supplies the saturated continuation that joins the [four-line cap](EXACT-FOUR-LINE-CAP.md) to the switch strip.

## 1. Exact saturated branch

For the four-column block take the two outer projective gaps equal to $\alpha=\arccos c$. The positive distinguished entry is $w=\cos\phi$ and the positive diagonals are $p=(\sqrt{1-c^2}\sqrt{1-w^2}-cw)_+$. On the saturated branch
$$
w=W(c)=3c-4c^3,\qquad p=2c^2-1 .
$$
The other three normalized entries are $-c$. To evaluate $J_{\mathrm{sat}}$ use the [conditional cube formula](EXACT-FOUR-LINE-CAP.md#4-exact-finite-sparsity-evaluation) for the four rows and take the four stationarity equations in the two reflected squared lengths and the two reflected biases. The branch is the stationary tuple converging to the unique singleton optimizer, with the $c=r$ integral prescription in the [four-line cap proof](EXACT-FOUR-LINE-CAP.md#4-exact-finite-sparsity-evaluation). The same equations select the branch throughout the interval below the local switch. The argument below proves that this tuple gives the global value.

## 2. Threshold bounds for the singleton comparison

The [orientation and one-angle reduction](FOUR-LINE-INTERVAL.md) applies on $[r,h]$. For $c>r$, a global singleton optimizer lies in the positive-diagonal part of the angular domain $W(c)\le w<\sqrt{1-c^2}$. The saturated-side verifier uses a feasible trial below $0.19$. For a row with squared length $a$ and nonnegative bias magnitude $b=at$, the own singleton loss is
$$
O(a,t)=\frac{t^2(3+t)}{12}
       +\frac{(1-t)^3}{3}\left(a-\frac{t+2}{2(1-t)}\right)^2
       \quad(0\le t<1).
$$
At $t\ge1$ it is $1/3$. The first term bounds $t<0.78$. For $a\le1$, $O\ge(1-a)^2/3$. For fixed $a\ge1$, the minimizing threshold of the own term is $(a-1)/(a+1)$, with loss $(a-1)^2/[3(a+1)^2]$. These inequalities give the common search range $0.24<a<7.2$.

Set $u_j=g_j/a$ for the positive cross entries into the row. The bias derivative divided by $(1-t)^2$ is
$$
H(t)=\frac{1+t}{1-t}
     -a-a\sum_j\frac{(u_j-t)_+^2}{u_j(1-t)^2}.
$$
The factor multiplying $2/(1-t)^2$ in $H'(t)$ is
$$
1-a\sum_j\frac{(u_j-t)_+(u_j-1)}{u_j(1-t)}.
$$
Every summand being subtracted is nondecreasing in $t$. On its active interval its derivative, before multiplication by $a$, is $(u_j-1)^2/[u_j(1-t)^2]$, and at clipping it joins continuously to zero. Therefore $H$ increases and then decreases, with either portion possibly absent. Any interior threshold minimizing the row loss is an upward zero of $H$. A falling zero gives a local maximum and a zero at the maximum of $H$ has negative bias derivative on both sides. At the threshold boundary $t=0$ the necessary condition is $H(0)\ge0$.

At a fixed threshold, $H$ decreases in $a$ and in the independent ratios $u_j$. Thus the interval endpoints give upper and lower comparison functions of precisely the same form. If the upper function is negative and increasing at a trial threshold, it is negative at all smaller thresholds, excluding those thresholds including zero. If the lower function is positive at a trial threshold, a minimizing interior upward zero must be smaller. A zero threshold, when feasible, is also smaller. These rules justify the checked threshold enclosures even when individual positive cross entries clip. Floating-point approximations only propose threshold endpoints. The signs used to narrow or discard an interval are checked with outward rounding.

## 3. Saturation and uniqueness

The [saturated-side verifier](verify_four_line_saturated.cjs) covers the cap range from $r$ through $0.798$ in finitely many slabs. Each slab has a certified enclosing box in the squared lengths, thresholds and angle. The global search tests the four length derivatives, the bias conditions including at threshold zero, and the necessary angular conditions. The cover certifies a strictly positive $w$ derivative on every box that can contain a global singleton optimum. For every $c>r$ in these slabs, an optimum with $w>W(c)$ would be interior and would have zero derivative. Thus all the global optima saturate at $W(c)$.

At fixed saturated geometry, reflecting the frame swaps columns $0,3$ and $1,2$. The loss is invariant under this permutation. Use $(a,b)$ coordinates, with $b$ the nonnegative bias magnitude. The verifier forms a convex box by taking $b_i$ in the interval product of the certified length and threshold ranges. On this box it proves strictly positive curvature in the four antisymmetric directions. To see why this forces symmetry, join any global optimum to its reflected tuple by a segment. The segment stays in the box and its direction is antisymmetric. Equal loss at its two endpoints and strict convexity on the segment imply that the endpoints coincide. For the first two cap cohorts, the search obtains reflection before reducing the angular localization to three variables. Every surviving unrestricted box then has a checked antisymmetric curvature bound on its convex hull with its reflected box, expressed in $(a,b)$ coordinates. This suffices for the same segment argument at each candidate angle. For the other cohorts, the antisymmetric check is on the common box at the saturated angle. The verifier then proves positive curvature in the symmetric directions on the reflected subspace of the final box in either case. Hence there is at most one reflected global optimum. The projection of the Hessian is checked by interval Schur elimination on a finite cover in each mode.

A singleton optimizer in these boxes at $c>r$ has strictly positive bias magnitude in every row. If $b_i=0$, the one-sided bias equation gives $a_i+\sum_jg_j\le1$. The certified lengths exceed $1/2$, so every $g_j<a_i$. The derivative in $a_i$ at fixed bias is at most
$$
\frac{2(a_i-1)}3+\frac{2}{3a_i}\sum_j g_j^2
\le \frac23\sum_j g_j(g_j/a_i-1)<0,
$$
contradicting length stationarity. The strict inequality uses the positive diagonal result, which gives every row a positive incident entry.

On a compact cap interval strictly to the right of $r$, the [uniform singleton limit](FOUR-LINE-INTERVAL.md#2-exact-leading-reduction-and-the-next-jump) localizes every sufficiently sparse optimizer near the corresponding singleton optima. The positive angular derivative persists there, forcing saturation at finite $q$. The curvature bounds in the two reflection subspaces persist after scaling the full loss by $1/q$. On this neighborhood the empty-support term vanishes because the biases stay negative. The singleton terms retain strict curvature, and the multi-input conditional terms have uniformly Lipschitz gradients and scaled weights $O(q)$. Reflection and strict convexity on the symmetric subspace again give a unique optimizer. The established right-hand interval at $r$ covers the end where one singleton bias magnitude tends to zero. A finite overlapping cover makes the activation interval uniform. The result joins the [switch strip](FOUR-LINE-ENDPOINT.md#3-uniform-connection-to-the-detachment-cap) at $0.798$ by uniqueness.

## Reproduction

Run `node NeuralNetworkResearch/MAIS-O4/verify_four_line_saturated.cjs` for the saturated-side cover, and `node NeuralNetworkResearch/MAIS-O4/verify_four_line_frontier.cjs` for the switch and interior cover. A single saturated cohort can be replayed by passing its index from 0 to 5. The interval calculations leave all four lengths and biases free during the global search. Symmetry is obtained from the curvature checks.
