# The interior four-column branch from detachment to the five-line threshold

Set $h=\cos(\pi/5)$, $q=1-S$ and $v=q/3-q^2/4$. For every sufficiently small positive $q$, the four-feature constrained loss from the [detachment cap](LOCAL-FOUR-LINE-SWITCH.md) $c_{\mathrm{loc}}(q)$ up to $h$ is given by one globally minimizing four-column branch, unique up to column relabeling and orthogonal transformations. Its angle is interior for $c>c_{\mathrm{loc}}(q)$. The five-feature loss on this interval below $h$ adds $v$ for the dropped column. In particular its left limit at $h$ is determined exactly. At $h$ itself the [regular pentagon branch](EXACT-FIVE-LINE-CAP.md) takes over.

## 1. Global localization and curvature

Use the [one-angle geometry](FOUR-LINE-INTERVAL.md). The two positive normalized cross entries are $w=\cos\phi$ on edge $03$ and $p=\sqrt{1-c^2}\sqrt{1-w^2}-cw$ on edges $02$ and $13$. The four-column singleton objective in these coordinates is the sum of the four own terms and the six directed leakage terms. For squared lengths $a_i$ and bias magnitudes $b_i=a_i t_i$, each leakage term with Gram coefficient $g>0$ is $(g-b_i)_+^3/(3g)$.

On $0.808\le c\le0.809017$ the [frontier verifier](verify_four_line_frontier.cjs) checks a common feasible trial with singleton loss below $0.058$. The [bias elimination and compact bounds](LOCAL-FOUR-LINE-SWITCH.md#5-exact-bias-elimination-for-the-global-singleton-comparison) apply with this budget. Using the length, bias and angular first-order conditions and interval comparisons with the trial, the verifier confines all global singleton optimizers to
$$
\begin{aligned}
a_0,a_3&\in[1.322,1.340],&a_1,a_2&\in[1.267,1.285],\
t_0,t_3&\in[0.194,0.204],&t_1,t_2&\in[0.150,0.160],&
w&\in[0.345,0.358].
\end{aligned}
$$
This box is strictly separated from the saturated endpoint $w=3c-4c^3$ and from $p=0$. The comparisons leave all four lengths free and do not impose reflection symmetry.

For the curvature check the verifier encloses the optimizer in a convex box in $(a,b,w)$ by taking $b_i$ in the interval product of its length and threshold bands. All six directed positive cross entries are above the corresponding bias magnitudes throughout the box. If $r=b_i/g$, the leakage term has second derivatives
$$
\ell_{gg}=\tfrac23(1-r^3),\qquad
\ell_{gb}=r^2-1,\qquad
\ell_{bb}=2(1-r).
$$
The verifier combines these derivatives with the elementary Gram derivatives of $g=\rho\sqrt{a_i a_j}$ and the own-row Hessian. Interval Schur elimination, starting with the four diagonal bias pivots, certifies positive definiteness of the full Hessian on a finite cover of the convex box. Strict convexity and interval localization therefore give a unique global singleton optimizer at each cap in the interval. Reflection then gives equal lengths and thresholds on columns $0,3$ and on columns $1,2$.

## 2. Exact finite-activation branch and left limit

The uniform compactness and singleton expansion from the [four-line reduction](FOUR-LINE-INTERVAL.md#2-exact-leading-reduction-and-the-next-jump) localize every finite-$q$ optimizer near the singleton optima in this cap interval as $q\downarrow0$. The localization and curvature inequalities have strict margins on a compact interval. Thus the Hessian lower bound persists for the scaled singleton terms on a common neighborhood in the convex coordinates. The multi-input terms have uniformly Lipschitz gradients by the [conditional own-coordinate bound](EXACT-FOUR-LINE-CAP.md#6-exact-evaluation-throughout-the-right-hand-interval). Their contribution to the lower curvature bound of the loss divided by $q$ is $O(q)$. The empty-support loss is zero in the negative-bias neighborhood. It follows that for all sufficiently small $q>0$ the full loss is strictly convex there. Since every optimizer is localized, there is a unique minimizing tuple. Its angle remains interior.

For the exact value, use the [conditional cube integrals](EXACT-FOUR-LINE-CAP.md#4-exact-finite-sparsity-evaluation) with all four inputs. Set $a=(A,A',A',A)$, $b=(B,B',B',B)$ and take the five stationary equations in $(A,A',B,B',w)$ on the interior branch just identified. The loss of this unique stationary tuple in the localized neighborhood is $P_{4,2,1-q}(c)$. For five features and $c<h$ add $v$. At $c=h$, [left continuity of the four-feature frontier](PLANAR-CONTINUITY-AND-SWITCH.md#1-left-continuity-away-from-packing-thresholds) gives
$$
P_{5,2,1-q}(h^-)=v+P_{4,2,1-q}(h).
$$
Thus the same five-equation prescription at $c=h$ gives the exact left limit.

The [rational endpoint verifier](verify_four_line_endpoint.py) isolates the symmetric interior singleton root at $h$. It uses the rationalized angle variables of the [switch proof](LOCAL-FOUR-LINE-SWITCH.md#1-coordinates-and-exact-singleton-objective), together with $4c^2-2c-1=0$, and checks that the root lies inside the global localization box. It certifies
$$
0.053634199<A_4(h)<0.053634202.
$$
The conditional cube-vertex signs are strict there, so the endpoint branch also has an analytic extension in $(q,c)$ locally after scaling the loss by $q$. Comparing the exact pentagon value at $h$ with the four-column left limit gives
$$
P_{5,2,1-q}(h^-)-P_{5,2,1-q}(h)
=q\,[1/3+A_4(h)-\kappa_5]+O(q^2).
$$
The coefficient in brackets belongs to $(0.3078393,0.3078395)$.

## 3. Uniform connection to the detachment cap

The full interval check first localizes the singleton optima jointly for $0.796\le c\le h$ with a common feasible trial of loss below $0.058$. Each smaller cap slab then starts from those proved bounds. The interval loss comparison can subtract a feasible trial at the same cap before applying the mean-value bound. Along the cap direction it encloses the difference of the two cap derivatives. Starting witnesses and localization bands chosen from numerical solves only propose endpoints for these checks.

The verifier covers $[0.799,h]$ by eleven overlapping or endpoint-sharing cap slabs. Every slab has a strict angular separation and positive definite Hessian on its localization box, as in §1. The compactness and curvature argument of §2 gives unique global interior optimizers on each slab at small positive $q$. Taking the minimum of the finitely many positive limits on $q$ makes the result uniform. The optima agree on overlaps by uniqueness.

On the remaining strip $[0.798,0.799]$, interval localization and curvature give the same uniqueness, allowing the angular endpoint. Write $y=(a,b)$, $W(c)=3c-4c^3$ and let $F$ denote the singleton objective in $(y,w,c)$. At a saturated stationary point with $w=W(c)$ the boundary angular derivative after optimizing $y$ is $\Gamma(c)=F_w(y(c),W(c),c)$. At a zero of $\Gamma$, its derivative is
$$
\Gamma'(c)=F_{wc}+W'F_{ww}
  -F_{wy}F_{yy}^{-1}(F_{yc}+W'F_{yw}).
$$
The verifier checks that this derivative is strictly negative on the candidate strip boxes for reflected lengths and biases. Reflection is justified by the unrestricted global localization and curvature, which precede this check. The profiled derivative of $F_w$ in the free angular direction is a positive Hessian Schur complement. The two signs persist at small positive $q$ for the scaled exact objective. Indeed all relevant cross coefficients stay nonzero there, and for supports with at least two active coordinates the truncated-power formula yields continuous second derivatives. Their scaled probability weights are $O(q)$.

To change between the angular endpoint and the interior, the unique optimizer must pass through a zero of the boundary angular derivative. This follows from continuity of the constrained optimizer and the interior stationary equation. By the two checked strict signs and the implicit function theorem, every such zero changes the angular constraint from active to inactive as $c$ increases. Thus a branch cannot return from the interior to the endpoint on the strip. The certified transition of the [local switch proof](LOCAL-FOUR-LINE-SWITCH.md) lies inside the strip for small $q$, so it is the only switch there. The interior branch joins the slab at $0.799$ and extends continuously to $h$. The same argument identifies the saturated branch on the strip below the switch.

## Reproduction

From the repository root, run `node NeuralNetworkResearch/MAIS-O4/verify_four_line_frontier.cjs` and `python -B NeuralNetworkResearch/MAIS-O4/verify_four_line_endpoint.py`. Pass `--endpoint` to the Node verifier to replay only the five-line endpoint slab. The pentagon coefficient uses the threshold bracket checked by `verify_five_line_cap.py`.
