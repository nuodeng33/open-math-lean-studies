# The remaining four-line angle detaches from the cap

Let $q=1-S$, $r=\cos(\pi/4)$, $h=\cos(\pi/5)$ and $d=\cos(2\pi/5)$. At a cap $c\in[r,h]$, put $\alpha=\arccos c$. In the [one-angle reduction](FOUR-LINE-INTERVAL.md), the projective gaps of the four-column optimizer, in order, are
$$
(\alpha,\ \pi-\phi-2\alpha,\ \alpha,\ \phi),\qquad
\alpha\le\phi\le\pi-3\alpha .
$$
The pair on the last gap has positive inner product, the other adjacent pairs have negative inner product, and the two diagonals have the same signed normalized entry. Call the upper angular endpoint $\phi=\pi-3\alpha$ saturated.

For some $\varepsilon,q_0>0$, at every $c\in[h-\varepsilon,h]$ and $0<q<q_0$ every four-feature optimizer has $\alpha<\phi<\pi-3\alpha$. For five features this holds for the four stored columns whenever $c<h$ in the same interval. Since the [right-hand branch at $r$](EXACT-FOUR-LINE-CAP.md#5-exact-geometry-on-a-right-hand-interval) is saturated, the remaining angular constraint changes activity somewhere between the packing caps. The proof gives two neighborhoods with different optimizer structure. It does not identify all transition caps.

## 1. A lower bound for all saturated singleton configurations at $h$

At $c=h$ the saturated angular frame has three positive entries of magnitude $d$ forming a path on four vertices. Its middle two vertices each have two positive neighbors, and each outer vertex has one. The opposite signs contribute zero to the singleton leakage when biases are nonpositive. For the leading singleton problem it suffices to bound models whose objective is below $2/25$. As in the [five-line cap proof](EXACT-FIVE-LINE-CAP.md#2-a-global-length-and-bias-comparison-at-the-cap), the own-row lower bound then forces squared lengths into $[1/2,3]$, so all ratios $u_{ij}=d\sqrt{a_j/a_i}$ belong to $[1/8,19/25]$. If the objective is at least $2/25$ it already exceeds the bound sought below.

Use the relaxed row gains
$$
I_k(u)=\max_{0\le t<1}
\frac{4-3t^2-t^3}{12\bigl(1+k(u-t)_+^3/[u(1-t)^3]\bigr)}
\quad(k=1,2).
$$
Write $\mu_k=-I_k'(d)>0$. On the indicated ratio interval both profiles satisfy
$$
I_k(u)\le I_k(d)-\mu_k(u-d).
$$
The two-leak tangent is proved in the [five-line cap note](EXACT-FIVE-LINE-CAP.md#2-a-global-length-and-bias-comparison-at-the-cap). For the one-leak profile follow the same argument. Its threshold is the unique root in $(0,u)$ of the [one-leak derivative polynomial](EXACT-FOUR-LINE-CAP.md#2-the-acute-pair). For $1/4\le u\le2/5$, the maximizing ratio $w=t/u$ belongs to $(1/2,3/5)$, and the Hessian of $F_1(u,uw)$ in $(u,w)$ is negative definite on that rectangle. The [exact arithmetic certificate](verify_four_line_interior.py) checks the two root signs and the Hessian signs with rational Bernstein coefficients. Taking the maximum over the common $w$ interval gives strict concavity of $I_1$ there. Its tangent at $d$ is obtained by differentiation at its interior threshold. On the two exterior intervals, the verifier bounds the decreasing profile from above and the tangent from below using rational root brackets. It checks the strict comparison there by subdividing each exterior interval.

As in the five-line comparison, convexity of $(u-t)_+^3/u$ lets us bound each middle row's gain by $I_2$ evaluated at the mean of its two positive ratios. An outer row uses $I_1$ directly. The two directions of the central edge contribute tangent slopes $-\mu_2/2$ each. Their sum after subtracting the values at $d$ is nonpositive, since $u_{ij}u_{ji}=d^2$ implies $u_{ij}+u_{ji}\ge2d$.

Each of the two outside edges contributes the tangent terms
$$
-\frac{\mu_2}{2}(u-d)-\mu_1(v-d),\qquad uv=d^2 .
$$
By the arithmetic-geometric mean inequality this is at most $d(\sqrt{\mu_1}-\sqrt{\mu_2/2})^2$. The singleton loss of any saturated frame, including asymmetric lengths and biases, is therefore at least
$$
\frac43-2I_1(d)-2I_2(d)-2d(\sqrt{\mu_1}-\sqrt{\mu_2/2})^2
>\frac{27}{500}.
$$
The last strict inequality uses outward rational bounds on both tangent values and slopes. The verifier in fact certifies a lower bound of $0.0542705$. The comparison uses a relaxation of each row scale and applies to arbitrary lengths and biases.

## 2. An interior frame beats the entire saturated family

Still at $c=h$, choose $\cos\phi=351/1000$. This lies strictly between $d$ and $h$, so $\alpha<\phi<\pi-3\alpha$. The diagonal normalized entry is
$$
p=\sqrt{1-h^2}\sqrt{1-(351/1000)^2}-h(351/1000).
$$
Give both middle columns squared length $133/100$ and threshold $1/5$, and both outer columns squared length $127/100$ and threshold $77/500$. Set each bias equal to minus its squared length times its threshold. On these rows the own singleton term and the leakage from each positive entry are the elementary integrals in the four-line proof. The certificate bounds $0<p<2665/10000$, bounds both square-root length ratios from above, and uses monotonicity of the leakage in its positive ratio. The resulting entirely rational upper bound on the singleton loss is strictly below $0.0536937$.

By the [uniform expansion](FOUR-LINE-INTERVAL.md#2-exact-leading-reduction-and-the-next-jump), finite-$q$ optimizers with $c\to h$ and $q\downarrow0$ have cluster points minimizing the leading singleton objective at $h$. This uses continuity of the four-column leading value at $h$, established by angular deformation and compactness. A sequence of optimizers with $\phi=\pi-3\alpha$ would limit to a saturated optimizer at $h$, which the strict comparison excludes. A sequence with $\phi=\alpha$ would limit to a singleton minimizer at $h$ with $\phi=\pi/5$, whereas every leading optimizer at that cap has $\phi>\pi/2-\pi/5$, by the [positive diagonal argument](FOUR-LINE-INTERVAL.md#3-both-outer-gaps-saturate-at-positive-sparsity). These two exclusions give the uniform two-parameter neighborhood claimed above. Since the compact sets of leading optima at $h$ are strictly separated from both angular endpoints, the angle of finite-$q$ optima is also separated from both by a positive margin after shrinking the neighborhood.

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_four_line_interior.py` from the repository root. The script checks the profile and comparison inequalities with rational and algebraic arithmetic. An independent Sol review checked the global tangent bounds, path comparison and finite-$q$ transfer, and independently replayed the arithmetic. It identified an endpoint choice for the positive-diagonal assertion, corrected in the current certificate. The reduction from the inequalities to finite-$q$ optimizers uses classical compactness and the uniform asymptotic expansion.
