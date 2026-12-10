# O5 ReLU: non-determinism for every tuple and a reduction of the zero-limit problem

This concerns the original [MAIS-O5](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O5.md) black-box character weights, for a finite group $G$, positive width, $\lambda,\tau>0$, and every measurable choice of complete Clarke trajectories. Use probability-normalized inner products on the full multiplication table, mean cross-entropy $\ell$, and Euclidean parameter norms. The first result below excludes a point mass for *every* accumulation point of the ReLU selection laws for every nontrivial group. It does not assume the existence asserted in part (a). The second result identifies a finite set of possible resonant decays and extends the earlier angular convergence argument beyond supercritical decay.

## 1. Non-determinism, without assuming a limiting law

Let $g=|G|>1$, let $F^\circ$ denote the logits after centering over the answers, and put $C(\theta)=\mathbb E_{a,b}F^\circ_\theta(a,b,ab)$. This is continuous and positively homogeneous of degree two. Let $\Lambda=\max_{\|x\|=1}C(x)$. In one neuron take $u=v=2\mathbf 1_{\{e\}}-1$ and $w=\mathbf 1_{\{e\}}$, with all other parameters zero. The preactivation is positive only at $(e,e)$, where the uncentered logit is $2\mathbf 1_{\{e\}}$. Thus this network has $C=2(g-1)/g^3$ and squared norm $2g+1$. Its unit direction has
\[
\kappa=\frac{2(g-1)}{g^3(2g+1)}>0,
\qquad \Lambda\ge\kappa.
\]
The character identity for $g\mathbf 1_{\{c=ab\}}$ and the unit norms of the character tensors give, with $D=\sum_{\rho\ne\mathbf 1}\dim\rho$ (count all irreducibles before pairing conjugates),
\[
 C(\theta)\le D\,\|F^\circ_\theta\|_2\,\max_{[\rho]} b_{[\rho]}(\theta).
\]
Indeed, the inner product with any one unit character tensor is bounded in modulus by the norm of the orthogonal projection onto its conjugacy-class span. The trivial coefficient is zero by centering. The bound $\|F^\circ_\theta\|_2\le\|\theta\|^2$ follows from $(u_i(a)+v_i(b))_+|w_i(c)|\le (u_i(a)^2+v_i(b)^2+w_i(c)^2)/\sqrt2$ and the fact that centering is an orthogonal projection.

The empty-set event includes the initialization orthant on which every input parameter is negative. Every trajectory there uniformly shrinks under decay, all gates stay strictly off at all finite times, and all spectral weights vanish. This orthant has Gaussian probability $p_0=2^{-2gm}$, with no restrictions on the readouts.

Write $\theta=r x$, $s=r^2$, and let
\[
 J(x,s)=\frac{\ell(s F^\circ_x)-\log g}{s}, \qquad J(x,0)=-C(x).
\]
Its continuous extension follows uniformly on the sphere from smoothness of $\ell$. As in the [critical sign argument](../MAIS-O57/CRITICAL-SIGN-SELECTION.md), convexity gives $J_s\ge0$ and $J\ge-C(x)$. The radial equality $s'=-4s(\lambda+J+sJ_s)$ holds for every Clarke choice at almost every time, by homogeneity along the positive ray. A nonzero starting norm stays nonzero at finite time by the local bound on all subgradients by a constant times $r$. Combining this equality with $E'=-\|\theta'\|^2$ gives
\[
 J'=-\|x'\|^2+J_s s'.
\]
Choose $a=\min(\lambda,\kappa/2)>0$. On the entire region $J\ge-a$, the radial factor is nonnegative, so $s'\le0$ and $J'\le0$. Therefore $(J+a)_+$ is nonincreasing, by the absolutely continuous positive-part chain rule. In particular any trajectory starting with $J<-a$ satisfies $J\le-a$ throughout. This barrier works for all positive decays, including when the norm is not globally monotone. The centered correlation of the unit direction then satisfies $C(x)\ge a$, so $\max b_{[\rho]}\ge a/D$ at every time.

**Explicit positive Gaussian mass.** The logit of a unit parameter vector lies in $[-1,1]$, so the second derivative of $\ell(s F^\circ_x)$, a mean of softmax variances, is at most $1$ (centering does not change the variance). This gives $J\le-C(x)+s/2$. On the unit parameter sphere $C$ is $8$-Lipschitz: split each logit difference into input and output differences, use ReLU's Lipschitz bound and Cauchy–Schwarz, then account for at most a factor two from centering. More explicitly the uncentered sup-norm difference is at most $\sqrt{2}(\|x\|+\|y\|)\|x-y\|$. For the above unit spike $x_0$, let $r_0^2=\kappa/4$ and $\delta=\kappa/128<1/2$. In the ball $\|\theta-r_0 x_0\|<r_0\delta$, normalization changes the direction from $x_0$ by at most $2\delta$. Thus $C(x)>7\kappa/8$, $s\le9\kappa/16$, and $J<-\kappa/2\le-a$. In dimension $n=3gm$ this ball contains the open cube of coordinate half-width $r_0\delta/\sqrt n$ about its center. The Gaussian density on it is at least its minimum for $\|\theta\|\le r_0(1+\delta)$. Consequently the nonempty-set event has probability at least
\[
 p_1=\left(\frac{2r_0\delta}{\sqrt n}\right)^n(2\pi\tau^2)^{-n/2}
     \exp\!\left(-\frac{r_0^2(1+\delta)^2}{2\tau^2}\right)>0.
\]

For every $0<\varepsilon<a/D$ and $t\ge0$, the selection law obeys $p_0\le\mu_t(\varnothing)\le 1-p_1$. The state space is finite, so every subsequential limiting law satisfies the same inequalities and is non-deterministic. If a limit exists, this answers (b) for the given tuple. For the trivial group the key set is always empty. No conclusion is made about two successful predictors, or about the values of the probabilities of individual nonempty sets.

## 2. Every zero-limit solution has a limiting leading correlation

Suppose a complete nonzero trajectory tends to zero, at *any* $\lambda>0$. Then $E$ decreases to $\log g$, so $\lambda+J\ge0$ throughout. This replaces the supercritical assumption in the radial inequality: $s'\le0$ and $J'\le-\|x'\|^2$. Since $J\ge-\lambda$, it follows that $C(x(t))\to c_*=-J_\infty\le\lambda$ and $\int_0^\infty \|x'\|^2<\infty$. The limit of $C$ uses $J(x,s)+C(x)=O(s)$ uniformly. If every initial output mean is zero, $c_*$ may be negative a priori. Under Gaussian initialization at least one mean is nonzero almost surely. The mean satisfies $\bar w_i(t)=e^{-2\lambda t}\bar w_i(0)$ because the cross-entropy derivative sums to zero over answers. If $c_*<0$, the radial equation forces $r(t)=O(e^{-(2\lambda+\delta)t})$ for some $\delta>0$, contradicting that conserved rescaled mean. Thus $c_*\ge0$ almost surely for every selection.

The [angular formula](PROJECTIVE-SUPERCRITICAL.md) $x'=P_x\xi+O(s)$ with $\xi\in\partial_C C(x)$ holds for every decay, since its derivation is just the uniform Taylor bound for the logit gradient. On the unit sphere take the finite family of gate faces, with each face in the linear subspace cut out by its zero gates. The tangent restriction of every adjacent derivative of $C$ on such a subspace agrees with the gradient of its quadratic formula $x^\top A x$. In particular for a unit point on the face one has $\|P_x\xi\|\ge 2\|(A-C(x)\mathrm{Id})x\|$. Pick times tending to infinity with $\|x'\|\to0$ from a full-measure set where the differential equation holds, and a subsequence on one face. Taking a convergent direction subsequence gives a unit eigenvector of that fixed matrix with eigenvalue $c_*$. The possible $c_*$ therefore form a finite set depending only on $G$ and the width, the union of the face spectra. The proof does not require that every trajectory has a limit direction at this stage.

If $c_*<\lambda$, the radial equation gives exponential decay of $s$ on the tail: the factor $\lambda+J+sJ_s$ is eventually bounded below by $(\lambda-c_*)/2>0$. The proof of convergence of $x$ in [the supercritical note](PROJECTIVE-SUPERCRITICAL.md) uses exponential decay only to control the $O(s)$ angular error. It applies on this tail, or one can use the [facewise square-root estimate and perturbed energy argument](../MAIS-O52/FREQUENCY-COUNT.md#1-individual-rates-and-the-amplitudes-of-ties) for the full parameter sphere in place of the single-neuron sphere. In particular, outside the finitely many positive resonant decays, every zero-limit trajectory has a limiting direction. If $c_*>0$, its centered tensor cannot vanish, so all normalized spectral weights converge on it. More generally the same is true whenever the limiting direction has a nonzero centered tensor, even with $c_*=0$.

This reduction by itself leaves two cases for part (a): zero-limit trajectories with $c_*=\lambda$ at a resonant decay, and zero-limit trajectories with a vanishing centered tensor at their limiting direction. The latter have $c_*=0$ even at a generic decay. A direction limit alone does not settle the relative logit weights on that set. The [separate zero-endpoint analysis](RELU-ZERO-ENDPOINTS.md) resolves both cases using two different asymptotic arguments. The non-determinism result of §1 holds independently of endpoint convergence.

Classical proofs using the stated stratifiable energy identity. [Lean verifies](../Formal/README.md) the exact spike, finite spectral threshold implication given the regular-character identity, barrier derivative sign given the trajectory identity, and the face eigenvalue variance bound. The [independent AI review](RELU-ENDPOINT-REVIEW.md) checked the quantitative bounds as well as the endpoint arguments.
