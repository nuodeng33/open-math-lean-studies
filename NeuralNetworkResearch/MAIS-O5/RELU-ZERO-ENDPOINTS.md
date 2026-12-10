# ReLU selection-law existence at every positive decay

For every finite group, finite positive width, positive decay and positive Gaussian scale in [MAIS-A5, Problem 5.1(a)](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A5/MAIS-A5.tex#L235), the limiting ReLU key-set law exists for every measurable selection of complete Clarke trajectories and every threshold outside a countable set for that selection. In fact each individual trajectory has either eventually zero centered logits or a limiting unit centered-logit tensor. The [independent AI review](RELU-ENDPOINT-REVIEW.md) records the proof checks and the [Lean companion](../Formal/README.md) records the formal scope. The argument below treats the two zero-endpoint regimes and shows how higher-order cancellation terminates. The [earlier proof](PROOF.md) covers the quadratic activation.

## 1. Face equations and the radial quotient

Write $g=|G|$, $V(\theta)=F^\circ(\theta)$ for the per-input centered logits, $\ell(V)$ for mean cross-entropy, and $C(\theta)=g^{-2}\sum_{a,b}V(\theta)(a,b,ab)$. Use Euclidean parameter norms. The conclusion for the trivial group is immediate, so take $g>1$. The gates cut parameter space into finitely many relatively open polyhedral cones, including their lower-dimensional faces. On a face of linear span $L$, $V$ agrees with a quadratic polynomial $V_L$ on $L$ and $C(x)=\langle x,A_Lx\rangle$ for a symmetric $A_L:L\to L$. Adjacent formulas agree on their common face and, as polynomials, on its linear span.

At almost every time spent in a face, the velocity is tangent to $L$. This follows by differentiating each zero gate preactivation on its time-level set. The projections onto $L$ of all adjacent chamber gradients of the objective coincide with its gradient restricted to $L$. Thus the actual velocity equals the negative restricted gradient, including for a trajectory sliding on a gate tie. In particular

\[
 \dot\theta=M_L\theta+e(t),\qquad M_L=2(A_L-\lambda I),\qquad
 \|e(t)\|\le K\|\theta\|\,\|V(\theta)\| .                                    \tag{1}
\]

Indeed $D V_L(\theta)=O(\|\theta\|)$, the derivative of $\ell$ at zero gives the term $-C$, and $D\ell(V)-D\ell(0)=O(\|V\|)$ on a bounded ball. The same common tangential derivative gives the chain rule $E'=-\|\dot\theta\|^2$ for $E=\ell(V)+\lambda\|\theta\|^2$. The [coercive definable-gradient argument](../MAIS-O57/PROOF.md) gives convergence of the parameters. To see that the endpoint is critical, take times on the full-measure set of the flow equation with speeds tending to zero, using the integrated energy identity, and pass to the limit in the closed Clarke graph. If this endpoint is nonzero its centered logits are nonzero, by the strictly positive radial derivative of the penalty at any nonzero parameter with zero centered logits. The origin is stationary and (1) prevents any trajectory from arriving there in finite time from a nonzero parameter, or departing there from zero, by Gronwall's inequality.

On a nonconstant trajectory approaching zero put $r=\|\theta\|$, $s=r^2$, $x=\theta/r$, $q=C(x)$, and

\[
 J(x,s)=\frac{\ell(sV(x))-\log g}{s},\qquad \delta=\lambda+J.
\]

On each face sphere, with uniform remainders also for the first angular derivative,

\[
 J=-q+sB(x)+O(s^2),\quad J_s=B(x)+O(s),\quad
 B(x)=\frac1{2g^2}\sum_{a,b}\operatorname{Var}_{c\sim\mathrm{Unif}(G)} V(x)(a,b,c).            \tag{2}
\]

Here $B$ restricts to a quartic polynomial $B_L$ on $L$. Convexity of $\ell$ gives $J_s\ge0$. The energy decreases to $\log g$, so $\delta=(E-\log g)/s\ge0$ on this entire trajectory, for all positive $\lambda$. The radial identity and the angular equation on the current face sphere are

\[
 s'=-4s(\delta+sJ_s)\le0,\qquad x'=-\nabla_{\mathbb S(L)}J,
 \qquad \delta'=-\|x'\|^2+J_s s'\le-\|x'\|^2 .                               \tag{3}
\]

The last identity follows by the chain rule on faces, or by differentiating $E=\log g+s\delta$ as in the [critical-decay argument](../MAIS-O57/CRITICAL-SIGN-SELECTION.md). Consequently $q$ tends to a number $c\le\lambda$. When $c<\lambda$, (3) gives exponential decay of $r$. Section 3 covers every exponentially decaying trajectory. Section 4 treats $c=\lambda$, where exponential decay is unavailable.

## 2. Two facts about finitely many quadratic faces

**Angular limit with a relative error.** Let $U(t)$, on a time tail, satisfy $U'=D_LU+e$ on the visited faces of a finite conic polyhedral fan. On each face $D_L$ is a symmetric operator on its span $L$. Suppose the quadratic expressions $\langle u,D_Lu\rangle/2$ are the restrictions of one continuous piecewise quadratic function on the fan and $\|e\|\le K e^{-bt}\|U\|$ for some $b>0$. The equation need only hold almost everywhere. If $U$ is nonzero on the tail, there are a real $\nu$, a nonzero vector $W$, and $\gamma>0$ such that

\[
 e^{-\nu t}U(t)=W+O(e^{-\gamma t}).                                                \tag{4}
\]

Here and below a zero solution on a tail is handled separately. The same relative error and bounded $D_L$ preclude finite-time arrival at or departure from zero while the estimate holds.

For a proof write $X=U/\|U\|$, $f(X)=\langle X,D_L X\rangle/2$ and $d=2f(X)$. Then $X'=(D_L-dI)X+O(e^{-bt})$ on a face, and $f'=\langle (D_L-dI)X,X'\rangle$. Set $z=e^{-bt}$ and $H=-f+Az^2$. Young's inequality gives $-H'\ge a(\|X'\|^2+z^2)$ for sufficiently large $A$ and some $a>0$. Therefore $f\to f_*$, and a small-speed subsequence on one face shows $d_*=2f_*$ is among the finitely many face eigenvalues. In a face eigenbasis, with $h>0$ the minimum distance from $d_*$ to any *different* eigenvalue, one has

\[
 |d-d_*|\le h^{-1}\|(D_L-d_*I)X\|^2
 = h^{-1}\big(\|(D_L-dI)X\|^2+(d-d_*)^2\big).
\]

If there is no different eigenvalue the left side vanishes identically. Absorbing the squared gap on the tail yields $\sqrt{H-H_\infty}\le K'(\|X'\|+z)$. Hence $H-H_\infty$ decays exponentially, and $-(\sqrt{H-H_\infty})'\ge a'(\|X'\|+z)$ bounds the remaining angular length exponentially. Finally $(\log\|U\|)'=d+O(e^{-bt})$ and $d-d_*$ decays exponentially. Integration gives (4) with $\nu=d_*$. This is the face estimate underlying the [single-neuron rate theorem](../MAIS-O52/FREQUENCY-COUNT.md), used here also for auxiliary vectors.

**Eigenvector on every remaining face.** Under the hypotheses of (4), after a time $T$ one has $W\in L$ and $D_LW=\nu W$ at almost every time in every visited face. To prove this put $Z=e^{-\nu t}U$, $v=Z-W$. The conic fan is unchanged by this positive rescaling. Every face met at arbitrarily large times has $W$ in its closure, since $Z\to W$ and there are finitely many faces. In particular $W$ belongs to its linear span. Near $W$, let $p(v)$ be the directional derivative at $W$ of the continuous piecewise quadratic function with face formulas $\langle z,(D_L-\nu I)z\rangle/2$. It is a continuous piecewise linear function. Indeed the sign of each strict defining inequality at $W$ is fixed locally, the ties at $W$ are resolved by $v$, and on each resulting face the ordinary linear and quadratic parts of the expansion agree with the adjacent expressions along their shared directions. On the visited face $p(v)=\langle b_L,v\rangle$ with $b_L=(D_L-\nu I)W\in L$. At almost every time there,

\[
 (p(v))'=\|b_L\|^2+O\big(\|b_L\|(\|v\|+e^{-bt})\big).
\]

The finite family of nonzero $b_L$ has a positive minimum norm. On a late tail $p(v)$ is therefore nondecreasing, with derivative bounded below by a positive constant during visits to faces with $b_L\ne0$. Its limit is $p(0)=0$, so the total time in those faces is finite. A face with $b_L=0$ must be reached at a finite time, since the time interval is infinite. At that visit $p(v)=\langle 0,v\rangle=0$. Monotonicity and the limit force $p(v)=0$ thereafter, hence $b_L=0$ almost everywhere thereafter. This permits isolated switching times and does not assume eventual residence in a single face.

## 3. Exponential collapse and cancellation to higher order

Suppose $\|\theta(t)\|\le K e^{-bt}$ for some $b>0$. The following induction shows that either $V(\theta(t))$ vanishes identically on a tail, or it has the asymptotic form $e^{\mu t}(V_0+o(1))$ with $V_0\ne0$. Crucially the error in (1) is bounded by $K e^{-bt}\|V(\theta(t))\|$, even after cancellations between neurons.

Maintain a partial parameter expansion

\[
 P(t)=\sum_{j=1}^k e^{\nu_j t}v_j,\qquad y=\theta-P,\qquad
 0>\nu_1>\cdots>\nu_k,\qquad y=o(e^{\nu_k t}).                                   \tag{5}
\]

Each $v_j$ is nonzero and $M_L v_j=\nu_jv_j$ on almost every occupied tail face (in particular $v_j\in L$ there). Start with the empty sum $P=0$ and $y=\theta$. Equation (1) gives $y'=M_Ly+e$ almost everywhere on that tail.

For clarity, the fixed fan in the $y$ variable can be constructed directly. For a linear gate form $d$, if some $d(v_j)$ is nonzero, the sign of its first nonzero coefficient determines the sign of both $d(P)$ and $d(\theta)$ on a tail by (5). In the quadratic correlation replace this ReLU by its indicated linear or zero formula. Retain the ReLUs for the other gates, for which $d(\theta)=d(y)$. This gives a continuous piecewise quadratic function on the conic fan of the retained gates, with the same quadratic expression as the original on every actually visited pattern (add the quadratic penalty with the sign for ascent). Specifically the potential is the extended $C-\lambda\|y\|^2$, evaluated in $y$ with the resolved gates replaced as described. The span $L$ is defined by the tied retained gates; none of the resolved gates is tied in the actual trajectory. On this $L$ its face derivative is $M_Ly$. Agreement on common boundaries follows either from the ReLU construction or from the shared polynomial restrictions. This justifies the use of Section 2 even though $y$ can have either sign on a previously resolved gate.

$V(P(t))$ is either identically zero on a tail or a finite sum of real exponential terms with leading coefficient $V_0\ne0$ and exponent $\mu$. This follows from the fixed signs on $P$, the remaining exact ties, and the degree-two logit formula. In the latter case append $h=e^{\mu t}$ to the residual, writing $U=(y,h)$; in the identically zero case take $U=y$. The extended matrix, if needed, is $D_L=M_L\oplus[\mu]$ and the extended potential adds $\mu h^2/2$. Since the logit map is Lipschitz on a bounded neighborhood of $P,\theta$,

\[
 \|e\|\le K e^{-bt}\big(\|y\|+\|V(P)\|\big)\le K' e^{-bt}\|U\| .
\]

If the unaugmented residual vanishes at a tail time, the relative estimate and Gronwall make it zero thereafter, so $V(\theta)=V(P)=0$ there. In all other cases apply (4), writing the limit coefficient as $W=(w,b_0)$ in the augmented case and $W=w$ otherwise.

* If $w=0$, the scalar coordinate is present and $b_0\ne0$. Its exact exponential forces $\nu=\mu$ and $b_0=1$. Then $y=o(e^{\mu t})$, hence $V(\theta)=e^{\mu t}(V_0+o(1))$ by the Lipschitz bound.
* If $w\ne0$, append $e^{\nu t}w$ to $P$. The previous residual estimate gives $\nu<\nu_k$ when $k>0$, and for the empty sum the exponential decay of $\theta$ gives $\nu<0$. Formula (4) gives the new little-oh estimate. The second fact in Section 2 proves $M_L w=\nu w$ on almost every occupied late face, also when the auxiliary scalar is present. Thus (5) is preserved.

Every added exponent is an eigenvalue of one of the **original** face matrices $M_L$, since $w\ne0$ and at least one actual face is occupied on a positive-measure set on the tail. Those matrices have a finite union of spectra. Strict descent therefore forces a terminal case after finitely many additions. This proves the claim, including cases in which the centered logits of several consecutive parameter approximations cancel exactly.

## 4. The borderline angular level $c=\lambda$

Here $\lambda>0$, so $B(x)$ on the compact sphere has a positive lower bound whenever $q=C(x)$ is close to $\lambda$. Indeed $B=0$ implies $V=0$ by (2) and centering, hence $q=0$. Thus $0<c_0\le J_s\le C_0$ on a tail. The spectral-gap estimate of Section 2, applied to $A_L$ at the fixed value $\lambda$, gives on that tail

\[
 |q-\lambda|\le K\|(A_L-qI)x\|^2\le K'(\|x'\|+s)^2.                              \tag{6}
\]

The eigenbasis proof works even on faces lacking eigenvalue $\lambda$, using the smallest distance of $\lambda$ to the finitely many different eigenvalues. The second inequality follows from (2) and (3).

First $0\le\delta\le K s$ eventually. Indeed, if $\delta\ge K s$ for a sufficiently large fixed $K$, (2) gives $\lambda-q\ge\delta/2$; then (6) gives $\|x'\|^2\ge c_1\delta$ on a late tail (there $s^2=o(\delta)$ in this region). Thus $\delta'\le-c_1\delta$ there, whereas $s'/s=-4(\delta+sJ_s)\to0$. Wherever $\delta/s\ge K$ its derivative is eventually at most $-(c_1/2)\delta/s$. Absolute continuity gives eventual entry into, and permanence in, $\delta/s\le K$.

Set $Q=\delta/s$ and introduce slow time $d\tau=s\,dt$. Equation (3) now gives

\[
 -s'/s^2=4(Q+J_s)\in[c_2,C_2].
\]

Integrating $(1/s)'$ shows $s$ is bounded above and below by positive multiples of $1/t$, hence $\tau\to\infty$. In slow time $-s_\tau/s\in[c_2,C_2]$. Write $D=\|x_\tau\|=\|x'\|/s$. Exact differentiation of $Q$ gives

\[
 Q_\tau=-D^2+(s'/s^2)(J_s-Q),\qquad
 |J_s-Q|\le |q-\lambda|/s+O(s)\le K s(1+D^2),                                  \tag{7}
\]

by (2) and (6). Choosing a sufficiently large constant $A$, first letting $s$ be small enough to absorb the $sD^2$ error, gives

\[
 H=Q+As,\qquad -H_\tau\ge a(D^2+s),\qquad H\downarrow H_\infty.                 \tag{8}
\]

We show the complementary gradient bound $(H-H_\infty)^\alpha\le K(D+\sqrt{s})$ on a tail, for some $1/2\le\alpha<1$. It suffices to consider $D\le1$ because $H$ is bounded. At almost every such time (2), (3) and (6) imply $|q-\lambda|=O(s^2)$ and $\|(A_L-\lambda I)x\|=O(s)$. By the finite spectral gap, $K_L=\ker(A_L-\lambda I)$ is nonzero on this face and $y=P_{K_L}x/\|P_{K_L}x\|$ satisfies $\|x-y\|=O(s)$. The quartic $B_L$ extended polynomially on $L$ is defined at $y$ even if this projection leaves the original face. From (2) we get

\[
 |H-B_L(y)|=O(s),\qquad \|\nabla_{\mathbb S(K_L)} B_L(y)\|\le K(D+s).           \tag{9}
\]

For the second bound, tangent vectors in $K_L\cap y^\perp$ are orthogonal to $x$ as well. Project the face angular equation $x'=2(A_L-qI)x-s\nabla_{\mathbb S(L)}B_L(x)+O(s^2)$ onto this subspace. Its projection kills the whole first term, since $P_{K_L}(A_L-qI)x=(\lambda-q)P_{K_L}x$. Division by $s$, followed by the Lipschitz bound for $\nabla B_L$ from $x$ to $y$, proves (9).

Apply the analytic Łojasiewicz gradient inequality on the compact sphere $\mathbb S(K_L)$ to the polynomial $B_L$ at level $H_\infty$. At regular points the inequality holds by a positive gradient lower bound. A finite cover of each level set, then the finite number of faces, gives one exponent $1/2\le\alpha<1$ and constants with $|B_L(y)-H_\infty|^\alpha\le K\|\nabla_{\mathbb S(K_L)} B_L(y)\|$ near that level. Levels absent from a face can be discarded for $D\le1$ on a sufficiently late tail by (9). This also covers a zero-dimensional sphere or a locally constant restriction. Now (9) and $s^\alpha\le\sqrt{s}$ give the claimed gradient bound. Together with (8) it yields

\[
 -\frac{d}{d\tau}(H-H_\infty)^{1-\alpha}\ge a'(D+\sqrt{s}) .                     \tag{10}
\]

The gap stays positive at every finite tail time by (8). The angular path therefore has finite length and tends to $x_*$. Its correlation is $C(x_*)=\lambda>0$, so $V(x_*)\ne0$. By homogeneity the unit centered logits tend to $V(x_*)/\|V(x_*)\|$.

## 5. Measurable selections and thresholds

At a nonzero endpoint continuity applies. At an exponentially decaying zero endpoint Section 3 gives the first nonzero tensor or eventual exact zero. At a borderline zero endpoint Section 4 supplies a nonzero tensor after cancellation of the common radial factor. The agenda assigns all weights zero to exact zero logits. Thus every weight has a limit on every trajectory. For each fixed measurable selection, the limiting weights are measurable, as seen by taking integer-time limits. Their laws have at most countably many atoms in total across the finitely many representation classes. At any other positive threshold the key set stabilizes almost surely. Bounded convergence for the indicators of its possible values gives convergence of its law. The exceptional set may depend on the measurable selection. No calculation of the limiting atom probabilities is needed for part (a).
