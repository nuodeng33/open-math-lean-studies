# Which feature survives strong interference regularization?

Consider the rank-one tied model in [MAIS-O50, parts 1 and 2](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O50.md), with any fixed $m\ge2$, $0<S<1$, and positive feature importances $J_i$. The entries of the single weight row are $w_i$, the biases are trainable, and the penalty is the ordered-pair sum $R=\sum_{i\ne j}w_i^2w_j^2$. The input coordinates are independent with law $S\delta_0+q\,\mathrm{Unif}[0,1]$, where $q=1-S$. Write $\nu=q/2$ for their mean and $v=q/3-\nu^2$ for their variance.

**Theorem.** Fix $w^0$ whose absolute values have a unique maximum, at index $k$, and set $b^0=0$. There is a finite $\lambda_0(w^0,S,J,m)$ such that for every $\lambda\ge\lambda_0$ and every complete Clarke gradient trajectory, the parameters converge and the limiting weight row is exactly $\operatorname{sgn}(w_k^0)e_k$. The retained feature has zero limiting bias. The theorem allows different limiting biases on the discarded features.

For the independent $N(0,\sigma^2)$ initialization with any fixed $\sigma>0$, the limiting weight law as $\lambda\to\infty$ is uniform on the $2m$ signed coordinate vectors. More precisely, the probability that the trained row equals the signed unit vector attached to the largest absolute initial weight tends to one. This holds for every choice of the measurable training laws, even when the choice varies with $\lambda$. Thus, with $(m,n)=(2,1)$ and $(J_1,J_2)=(1,I)$, for **every** fixed $I>0$,
\[
 \lim_{\lambda\to\infty}
 \big(\Pr(D_2),\Pr(A_2),\Pr(S_\pm),\Pr(O)\big)
 = (1/2,1/2,0,0).
\]
For part 2 in rank one, $\Pr[\mu(W_\infty)\le c]\to1$ for every $0\le c\le1$, including $c=0$. If $I\ne1$, the probability of ending above the globally optimal objective has limit inferior at least $1/2$. Storing only the less important feature incurs task loss at least $\max(1,I)v$, and storing only the more important one with optimal biases attains $\min(1,I)v$.

## 1. Initial suppression of the smaller coordinates

Write $E=L+\lambda R$. On each compact parameter set the Clarke subgradients of the task loss $L$ are bounded. Since $R$ is smooth, every trajectory satisfies almost everywhere
\[
 \dot w_i=-4\lambda w_i\sum_{j\ne i}w_j^2+f_i,\qquad
 \dot b_i=g_i,
\]
where $(f,g)\in-\partial^C L$. The bounds on $(f,g)$ are independent of $\lambda$. There is a short interval from time zero on which all the trajectories stay in a common compact set, uniformly in $\lambda$: up to first exit, $(\|w\|^2)'$ is bounded above by $2\|w\|\|f\|$ since the penalty contribution is nonpositive, and $\|\dot b\|$ is bounded. Take a ball in weights and a ball in biases each containing its initial point in the interior.

On the time scale $\tau=\lambda t$, solutions converge on each fixed finite interval to the pure penalty flow with biases zero. This follows by Grönwall applied to the smooth penalty field with uniformly $O(1/\lambda)$ perturbation. The pure penalty flow has an explicit solution. Put $A_i=(w_i^0)^2$ and define $s$ by $s(0)=0$,
\[
 \frac{ds}{d\tau}=8\prod_j(1-A_js).
\]
Then $w_i(\tau)^2=A_i\prod_{j\ne i}(1-A_js)$, as follows by differentiation. Signs of nonzero coordinates are preserved, $s$ increases to $1/A_k$, and the limiting row is zero off $k$, with
\[
 u_*=\operatorname{sgn}(w_k^0)
       \sqrt{A_k\prod_{j\ne k}(1-A_j/A_k)}\ne0.
\]
For $m=2$, the difference of squared weights is conserved by the pure penalty flow.

We need control past fixed fast times, since the penalty on the surviving coordinate involves $\lambda w_i^2$. Let $t_\lambda=(\log\lambda)^2/\lambda$. We claim, uniformly over the trajectories from the given initialization,
\[
 w_k(t_\lambda)\longrightarrow u_*,
 \qquad w_i(t_\lambda)=O(\lambda^{-1})\ (i\ne k),
 \qquad b(t_\lambda)\longrightarrow0. \tag{1}
\]
Take a large fixed $\tau_0$ and write $t_0=\tau_0/\lambda$. At $t_0$, fixed-interval convergence makes $w_k$ close to the corresponding pure-flow value and the other coordinates small. Until $t_\lambda$ or the first time $|w_k|=|u_*|/2$, whichever comes first, $|w_i|' \le-\lambda u_*^2|w_i|+K$ for $i\ne k$. Scalar comparison gives an exponential term $|w_i(t_0)|e^{-\lambda u_*^2(t-t_0)}$ plus $K/(\lambda u_*^2)$. In particular
\[
 \int_{t_0}^{t}\lambda\sum_{i\ne k}w_i^2
 \ \le\ C\sum_{i\ne k}w_i(t_0)^2+C(t-t_0)/\lambda .
\]
The equation for $\dot w_k$ bounds its displacement by a constant times this integral plus $K(t-t_0)$. Choosing $\tau_0$ sufficiently large excludes the first exit just described. Taking first $\lambda\to\infty$, then $\tau_0\to\infty$, proves the first limit; the scalar comparison gives the claimed $O(1/\lambda)$ bound, and bounded $\dot b$ gives the last limit.

## 2. The free-bias scalar flow

For the retained feature alone let $u$ be its weight, $a=u^2>0$, $b$ its bias, $J=J_k$, $H=(aX+b)_+$, and $A=\{aX+b>0\}$. Its unweighted risk is $F(a,b)=\mathbb E[(H-X)^2]$. The flow in these coordinates has $\dot a=-4aJ F_a$ and $\dot b=-J F_b$. Define
\[
 V(a,b)=(a-\log a-1)/4+b^2/2 .
\]
The following identity uses the bias as a dynamical variable:
\[
 \dot V=-J[(a-1)F_a+bF_b]
        =-2J\,\mathbb E[(H-X)^2\mathbf1_A]. \tag{2}
\]
For $a>0$ there is no derivative ambiguity on the positive-target part of the input. At the atom $X=0$ the squared positive part is continuously differentiable. The field is locally Lipschitz on $a>0$: on the uniform component a change of size $\delta$ in bounded coefficients moves the switching region by measure $O(\delta)$ when $a$ is bounded below.

Every solution starting at $(a_0,0)$, $a_0>0$, converges to $(1,0)$. The sublevels of $V$ are compact in $(0,\infty)\times\mathbb R$. For $a_0\le1$, the region $a\le1,\ b\ge0$ is invariant by the signs of the two derivatives at its faces. For $a_0\ge1$ the invariant region is $a\ge1,\ b\le0,\ a+b\ge1$. At the third face, $H-X=(a-1)(X-1)\le0$ on $A$, so both $\dot a$ and $\dot b$ are nonnegative. The first two faces follow by inserting $a=1$ or $b=0$ into the same derivatives. These inward inequalities for the locally Lipschitz field preserve the closed polyhedral regions. Every point in the resulting compact region has an interval of strictly active positive inputs. Consequently vanishing dissipation in (2) forces $aX+b=X$ on an interval, hence $(a,b)=(1,0)$. The invariance principle applied to (2) gives convergence.

## 3. Finite-time comparison and trapping for all later times

Let $h_i=w_i$ for $i\ne k$ and $u=w_k$. On any compact region with $|u|$ bounded below, the scalar comparison from §1 keeps all $h_i=O(1/\lambda)$ after (1), for as long as the region is occupied. On that interval the equations for $(u,b_k)$ differ from the scalar flow of §2 by $O(1/\lambda)$. Indeed the retained row's nuisance input is bounded by $\sum_{i\ne k}|uh_i|=O(1/\lambda)$. Its gradient in $a,b_k$ changes by $O(1/\lambda)$ by the switching-region bound in §2, also conditional on all nuisance inputs. Differentiation of every cross coefficient $uh_i$ with respect to $u$ supplies the factor $h_i$. All the corresponding task slopes are bounded on the compact region. The penalty contributes $-4\lambda u\sum_{i\ne k}h_i^2=O(1/\lambda)$. These bounds pass from differentiability points to the Clarke hull. In particular they impose no rule on a discarded bias at its zero gate.

For clarity about the compactness used in this comparison, take any fixed finite scalar-flow interval from $(u_*,0)$, and choose a compact tube in $(u,b_k)$ around it with $|u|$ bounded below. Allow all $|h_i|$ up to a fixed small positive radius. In this tube every discarded bias can be confined to $[-B,B]$ for some $B$ independent of $\lambda$. Choose $B>1+\sup_i\sum_j|w_iw_j|$ over the tube. Above the upper face all errors of that output are positive and its bias moves inward. Below the lower face the output vanishes on a neighborhood and the bias derivative is zero. Initial inclusion follows from (1). Applying the estimates up to first exit and Grönwall to $(u,b_k)$ shows uniform convergence on the prescribed finite interval, with time measured from $t_\lambda$. The dissipative bound on the $h_i$ keeps them inside their radii. Thus a first exit from the tube is impossible for sufficiently large $\lambda$.

Now choose a small positive $\epsilon$ such that $V\le2\epsilon$ implies $1/2<a<3/2$ and $a+b_k>1/2$. By §2 choose a finite time at which the scalar solution has $V<\epsilon/4$. The corresponding full flows have $V<\epsilon/2$ and $\max|h_i|\le M_0/\lambda$ at this time for sufficiently large $\lambda$. In the tube $V\le2\epsilon$, $|h_i|\le1$, bound the biases by the preceding barrier, enlarging $B$ to contain the entry values, and bound the task coordinate slopes by $K$. Choose $M>M_0+K$ fixed. As long as $V\le2\epsilon$, the barriers $|h_i|\le M/\lambda$ point inward because $\sum_{j\ne i}w_j^2\ge1/2$. Equation (2) holds with an $O(1/\lambda)$ additive error on this narrower tube. The dissipation in (2) has strictly positive minimum on $\epsilon\le V\le2\epsilon$: the active interval is nonempty, and $(1,0)$ is outside this compact annulus. For sufficiently large $\lambda$, $V$ is decreasing throughout the annulus. These two bounds keep every trajectory in $V\le\epsilon,\ |h_i|\le M/\lambda$ for all later times.

The trapped trajectory is bounded in all parameters. The objective is locally Lipschitz and semialgebraic: decompose the product law by its zero coordinates; on each surviving cube the gate is a halfspace and the integrand on each side is polynomial. On finitely many coefficient chambers the clipped cube can be triangulated with vertices rational in the coefficients, so its polynomial moments are semialgebraic; lower-dimensional coefficient faces obey the same construction. The stratified chain rule gives $E'=-\|\dot\theta\|^2$ almost everywhere. Uniformizing the Clarke Kurdyka–Łojasiewicz inequality on the compact cluster set gives finite length: if $\varphi$ desingularizes the energy gap, then $-(\varphi(E-E_\infty))'\ge\|\dot\theta\|$ until the gap vanishes. At zero gap the energy identity forces a constant trajectory. The limit is Clarke critical by closedness of the Clarke graph and a sequence of speeds tending to zero. See [Bolte, Daniilidis, Lewis and Shiota](https://arxiv.org/abs/math/0601530) and [Davis, Drusvyatskiy, Kakade and Lee](https://arxiv.org/abs/1804.07795).

## 4. A trapped critical point has exactly one nonzero weight

Write $a_i=w_i^2$, $c_{ij}=w_iw_j$, and regard each *unweighted* row risk $F_i$ as a function of its own slope $a_i$, its nuisance coefficients $c_{ij}$ and its bias. Denote its partial derivatives by $F_{i,a}$ and $F_{i,c_j}$. For $w_i\ne0$ the row is continuously differentiable in these variables by the positive-target argument of §2. Its critical bias satisfies $\mathbb E[(H_i-X_i)\mathbf1_{A_i}]=0$. Rows with $w_j=0$ contribute zero to the derivative in any nonzero weight $w_i$: their own preactivations depend on $w_i$ through $w_iw_j$, and their locally bounded task slopes are multiplied by $w_j$. This remains true in the Clarke hull even if a zero-weight row's bias is at a kink.

For the retained row, $\left|F_{k,c_j}\right|\le4v|c_{kj}|$ at bias stationarity. To see this, set $\psi_a(z)=\frac{d}{dz}\mathbb E[((aX+z)_+-X)^2]$. On $z\le-a$ it is zero, on $-a<z<0$ it equals $q(1-r)[a-1-(a+1)r]$ with $r=-z/a$, and on $z\ge0$ it is $2z+q(a-1)$. It is continuous and $2\max(1,q/a)$-Lipschitz, hence $4$-Lipschitz for $a\ge1/2$. With all nuisance coordinates other than $X_j$ fixed, their offset is $z_0$. Bias stationarity allows one to write $F_{k,c_j}=\mathbb E[(X_j-\nu)\psi_a(z_0+c_{kj}X_j)]$. The independent-copy covariance identity in $X_j$ gives the bound, including for negative $c_{kj}$.

For a nonzero discarded weight $w_i$, write $N_i=\sum_{j\ne i}|c_{ij}|=O(1/\lambda)$. If its row is active on a set of positive probability, stationarity gives $\mathbb E[H_i\mid A_i]=\mathbb E[X_i\mid A_i]\ge\nu$. Indeed $\Pr(A_i\mid X_i=x)$ is nondecreasing in $x$ by independence and $a_i\ge0$. Thus $b_i\ge\nu-a_i-N_i>N_i$ once $\lambda$ is large, so the row is strictly active everywhere. Bias stationarity now centers its affine residual and the independent-coordinate variance identities give
\[
 F_{i,a}=2(a_i-1)v,\qquad F_{i,c_j}=2v c_{ij}.
\]
An entirely inactive row with $a_i>0$ has all these first derivatives zero. Hence $|F_{i,a}|\le2v$ and $|F_{i,c_j}|\le2v|c_{ij}|$ for each nonzero discarded weight in the trapped region when $\lambda$ is large.

Suppose there were such a discarded weight $w_i\ne0$. Set $D_i=\sum_{j\ne i}w_j^2\ge1/2$ and $J_{\max}=\max_jJ_j$. Its stationary weight equation and the preceding bounds imply
\[
 \begin{aligned}
 4\lambda |w_i|D_i
 &\le 2 J_i |w_i||F_{i,a}|
    +\sum_{j\ne i,\,w_j\ne0}|w_j|\,|J_iF_{i,c_j}+J_jF_{j,c_i}|\\
 &\le 4J_{\max}v|w_i|+8J_{\max}v |w_i|D_i.
 \end{aligned}
\]
This is impossible if $\lambda>4J_{\max}v$. The earlier trapping requirement can impose a larger, initialization-dependent threshold. All discarded weights therefore vanish exactly. The remaining scalar row is active on an interval and stationary, so (2) forces $(a_k,b_k)=(1,0)$. The sign of $w_k$ is preserved by (1) and the subsequent lower bound on $|w_k|$. This proves the theorem.

Gaussian initial weights almost surely have a unique absolute maximum. Apply bounded convergence to the indicator of discrepancy with the signed maximizing coordinate along any sequence of penalties tending to infinity. The maximizing index is uniform by exchangeability, and its sign is independently unbiased. This proves the probability statements.

**Scope.** The argument establishes the rank-one strong-penalty limit in the actual freely biased model. It gives neither the event probabilities at a general finite penalty nor their monotonicity. The finite-penalty cutoff for a particular initialization is existential. Higher hidden dimensions, the privileged-basis model and the finite-penalty probability of nonconvergence remain separate questions. The [O44 sublevel convergence result](../MAIS-O44/PROOF.md) and [O51 static high-penalty classification](../MAIS-O51/WEIGHTED-BOUNDARY.md) concern different conclusions. The proof here is a classical candidate result. The exact algebra checks in [verify_tied_flow.py](verify_tied_flow.py) cover identities within the argument.
