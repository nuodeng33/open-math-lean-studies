# Exact high-sparsity value and right-hand geometry at the planar four-line cap

Let $q=1-S$, $v=q/3-q^2/4$, and $r=1/\sqrt2$. At $c=r$, four planar lines first become feasible. For all sufficiently small $q>0$, every constrained optimum with four or five features has exactly four nonzero columns. Their lines are equally spaced modulo $\pi$, with exactly one positive normalized inner product among the six pairs. In the five-feature problem the extra output is constant $q/2$, so $P_{5,2,1-q}(r)=v+P_{4,2,1-q}(r)$.

The two columns with positive inner product have a common squared length $A(q)$ and bias $B(q)$. The other two have a common squared length $D(q)$ and bias $E(q)$. All four numbers and the exact finite-$q$ loss are determined by the local analytic stationary system in §4. In particular
$$
P_{4,2,1-q}(r)=\kappa_4 q+O(q^2),
\qquad
\kappa_4=\frac23-2F(r,t_* )\simeq 0.1819159554,
$$
where the rational function $F$ and the unique quartic root $t_*\in(0,r)$ are given below. By the [exact left-hand frontier](EXACT-SPARSE-SHAPE-SWITCH.md), the downward jump for either four or five features is
$$
P_{m,2,1-q}(r^-)-P_{m,2,1-q}(r)
=\left(\frac13-\kappa_4\right)q+O(q^2).
$$

## 1. Limiting optimization over four lines

The [planar packing argument](ATTAINMENT-AND-PLANAR-JUMPS.md) forces four equal projective gaps of $\pi/4$ and precludes five nonzero columns. Going cyclically around the four projective lines, the product of the signs of the four adjacent inner products is negative: for representatives at angles $0,\pi/4,\pi/2,3\pi/4$, the product is negative, and changing the sign of a representative preserves the product. The two diagonals are orthogonal. Thus the number of positive pairs is one or three. Up to relabeling and an orthogonal map there is a single signed frame with one positive pair.

For any optimum with four nonzero columns, consider only the four stored inputs and outputs. The objective for these rows is independent of any fifth input. An explicit one-positive frame with squared lengths $2/3$ on its positive pair, unit lengths on the other columns and zero biases costs $(2/9)q+O(q^2)$ on this block. A fit with at most three nonzero columns pays at least $v$ in the four-feature problem or $2v$ in the five-feature problem. This proves the asserted support count at small $q$, using compact attainment. It also provides the following uniform bounds for the four stored columns of any optimizer. The [conditional own-row bound](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain) gives $L_i/q\ge (a_i-1)^2/(3(a_i+1)^2)$ for squared length $a_i\ge1$, so the lengths are bounded above since $L_i/q\le 2/9+O(q)$. The all-zero event gives $(b_i)_+=O(\sqrt q)$. If a stored bias were below minus its nonnegative own slope, its own singleton would cost $1/3$ conditionally. This gives a uniform lower bound on the biases. Also no length can tend to zero along an optimizing sequence: along a convergent subsequence the corresponding limiting bias is nonpositive, and that own singleton would again cost $1/3$.

Every cluster point therefore has positive lengths and nonpositive biases, with one of the two possible sign counts. Divide by $q$ and retain the singleton support terms for a lower bound. Conversely any fixed model with nonpositive biases has this singleton objective as the limit of its loss divided by $q$. Thus all cluster points of optima minimize this limiting objective. It consists of the four own reconstruction integrals and two directions of leakage for each positive pair, all other cross-singleton terms being zero. Dropping the leakage terms outside one positive pair gives a lower bound equal to the optimal two-column cost for that pair; the other two columns can have zero own risk by taking unit length and zero bias. The one-positive frame attains this lower bound. On a three-positive frame equality would force zero own risk on both columns outside the retained pair. Each extra pair is incident to at least one of those columns, and leaks into that column strictly because its bias is zero and both lengths are positive. Equality is therefore impossible. This also excludes the three-positive frame for all sufficiently small $q>0$, by the compactness just proved.

## 2. The acute pair

In a row of squared length $a$, write the bias as $-at$ and the positive off-diagonal Gram entry as $au$, where $u>0$ and $t\ge0$. If $t\ge1$ its own loss is $1/3$, which already exceeds the known two-column bound $2/9$. For $0\le t<1$ the row objective is
$$
\frac13-2a\,C(t)+a^2 M(u,t),\qquad
C(t)=\frac{(1-t)^2(t+2)}{6},\quad
M(u,t)=\frac{(1-t)^3+(u-t)_+^3/u}{3}.
$$
These coefficients integrate $x(x-t)_+$, $(x-t)_+^2$ and $(ux-t)_+^2$ over a unit interval. Completing the square gives the minimum over $a$ at $a=C(t)/M(u,t)$, with improvement
$$
F(u,t)=\frac{C(t)^2}{M(u,t)}
=\frac{4-3t^2-t^3}{12\bigl(1+(u-t)_+^3/[u(1-t)^3]\bigr)}.
$$
Use $I(u)=\sup_{0\le t<1}F(u,t)$. If the two squared lengths are $a_1,a_2$, the ratios $u_1=r\sqrt{a_2/a_1}$, $u_2=r\sqrt{a_1/a_2}$ have product $r^2=1/2$. Relaxing the requirement that the two minimizing row scales have this same ratio gives the lower bound $2/3-I(u_1)-I(u_2)$ on pair risk.

For $u\ge1$, the function $(u-t)/(1-t)$ is nondecreasing in $t$; the numerator of $F$ decreases, so $I(u)=1/[3(1+u^2)]$. For $0<u<1$, beyond $t=u$ the function $F$ decreases. On $0<t<u$ the derivative has the sign of
$$
N(u,t)=(u+1)t^4+(1-7u)t^3+(5u^2-u+2)t^2+
(-2u^3+5u^2-5u)t+2u^2(1-u).
$$
Substituting $t=uw/(1+w)$ and multiplying by $(1+w)^4/u^2$ gives coefficients, in increasing degree,
$$
\bigl(2(1-u),\ 3-3u-2u^2,\ -(1-u)^2,\ -3(1-u)^2,\ -(1-u)^3\bigr).
$$
Descartes' rule and the opposite endpoint signs give precisely one root, the unique maximizing threshold. This applies in particular to $t_*$ at $u=r$.

### Strict maximization of the relaxed improvement

The function $I$ is nonincreasing because $(u-t)_+^3/u$ is nondecreasing in $u$ for every $t$. For $u_1\le u_2$ with $u_1\le1/4$, the relaxed improvement is bounded by $1/3+I(2)=2/5$. For $1/4\le u_1\le2/3$, the [rational certificate](verify_four_line_cap.py) gives $I(u_1)+I(1/(2u_1))<12117/25000<2I(r)$. On each of 12 recursively bisected intervals $[l,h]$, monotonicity bounds the sum by $I(l)+I(1/(2h))$. At rational arguments below one the script bisects the unique root of $N$, then bounds the numerator at the lower end and the denominator at the upper end of the resulting threshold interval. The comparison at $r$ uses a single rational trial threshold and a rational upper bound on $r$.

The remaining ratios both lie in $[2/3,3/4]$. Here the exact signs $N(u,1/3)>0$, $N(u,2/5)<0$ put every optimal threshold in $(1/3,2/5)$. On the entire corresponding $(u,t)$ rectangle, the Hessian of $F(e^z,t)$ in $(z,t)$ is negative definite. For these signs the certificate uses positive rational Bernstein coefficients after clearing the positive denominators. Explicitly, put $p=u(1-t)^4(t+2)^2/12$, $d=u(1-t)^3+(u-t)^3$ so $F=p/d$ on the rectangle. It tests $-d^3 F_{zz}$ and $d^6(F_{zz}F_{tt}-F_{zt}^2)$ with $\partial_z=u\partial_u$. For a polynomial $\sum c_{kl}x^k y^l$ on the unit square with degrees $a,b$, its Bernstein coefficient of indices $i,j$ is $\sum_{k\le i,l\le j} c_{kl}\binom{i}{k}\binom{j}{l}/[\binom{a}{k}\binom{b}{l}]$; positivity of all coefficients implies the required signs. Apply strict concavity on the segment joining the two logarithmic ratios and their maximizing thresholds. The midpoint ratio is $r$, so the sum of improvements is at most $2I(r)$, with strict inequality for distinct ratios.

Thus the relaxed minimizer is symmetric. At that point both rows choose the same slope and threshold, so the relaxed lower bound is attained by the actual tied pair. This gives the unique limiting parameters within the labeled one-positive geometry,
$$
(A_*,B_*,D_*,E_*)=\bigl(C(t_*)/M(r,t_*),-t_* C(t_*)/M(r,t_*),1,0\bigr).
$$

## 3. Finite-$q$ symmetry and a nondegenerate exact system

Fix the one-positive signed frame and allow all eight length and bias coordinates to vary near the limiting tuple. Subtract from its loss the convex terms from the rows where none of their three relevant inputs fires, namely $(1-q)^3\sum_i (b_i)_+^2$, and divide by $q$. The resulting function has a uniform continuous Hessian near the limiting tuple, including at $q=0$, where it is the singleton objective. Indeed each remaining conditional integral has at least one nonzero coefficient of a uniform variable. Integrating a positive part to power two over the cube gives a finite sum of positive parts to power $2+d$ for a $d$-dimensional cube, divided by nonzero coefficients. Differentiating in the own slope once to obtain the cross term preserves two continuous derivatives when $d\ge2$. For $d=1$ with active own coordinate, the only possibly crossing vertex is the lower endpoint at bias zero in an unpaired row. The own integral there differs from the affine-output risk by a term of order three in the negative bias, with its first two derivatives vanishing at zero. This proves the asserted Hessian regularity. The relevant cube formula is displayed in §4.

The singleton Hessian at this point is positive definite. On each unpaired row the own term has Hessian $\bigl(\begin{smallmatrix}2/3&1\\1&2\end{smallmatrix}\bigr)$ in squared length and bias. Leakage from its negative links has zero Hessian at bias zero. For the acute pair use independent local coordinates $(\log u_1,t_1,t_2,a_1)$, so $u_2=1/(2u_1)$ and $a_2=2u_1^2a_1$. In the first three variables the Hessian of $-F(u_1,t_1)-F(u_2,t_2)$ is positive definite by the strict curvature bounds just proved. The two nonnegative complete-square remainders vanish at the optimum, and the first one has strictly positive second derivative along the remaining variable $a_1$. The change from lengths and biases to these coordinates is invertible locally, and the singleton gradient vanishes, so this proves the required positive definiteness. Taking a small convex neighborhood and then small $q$, continuity gives strict convexity for the scaled nonempty-support terms. Adding the convex empty-support terms preserves strict convexity.

All minimizers localize in this neighborhood, up to labels and an orthogonal map. The reflection exchanging the endpoints of the positive pair, and exchanging the other two lines, leaves the signed Gram geometry unchanged. Strict convexity gives a unique parameter tuple there, and reflection gives the stated equality of both paired lengths and biases.

## 4. Exact finite-sparsity evaluation

Write $R(q;a,b,h,k)$ for one output's risk with own squared length $a$, bias $b$, adjacent signed Gram entries $h,k$, and one orthogonal column. Set $g=(a,h,k)$, with index $0$ for the own input. For $H\subseteq\{0,1,2\}$, let
$$
M_H(b,g)
=\frac{\sum_{J\subseteq H}(-1)^{|H|-|J|}\bigl(b+\sum_{j\in J}g_j\bigr)_+^{2+|H|}}
{(3\cdot4\cdots(2+|H|))\prod_{j\in H}g_j}.
$$
With empty products set to one, this is the integral of the squared output over the conditional cube, by iterating the one-dimensional antiderivative of a positive part. The derivative $\partial_a M_H$, taken with the cross entries held fixed, equals twice the integral of own input times the output when $0\in H$. The exact row risk and total stored loss are
$$
\begin{aligned}
R(q;a,b,h,k)
&=\frac q3+\sum_{H}q^{|H|}(1-q)^{3-|H|}
\left(M_H(b,g)-\mathbf1_{0\in H}\partial_a M_H(b,g)\right),\\
J(q;A,B,D,E)
&=2R(q;A,B,rA,-r\sqrt{AD})+
  2R(q;D,E,-rD,-r\sqrt{AD}).
\end{aligned}
$$
This representation uses only rational operations, positive parts and a square root. The [vertex-sign certificate](verify_four_line_cap.py) checks that no acute row vertex vanishes at the limiting tuple, by isolating $t_*$ and bounding $A_*$. On an unpaired row exactly the vertex with all relevant inputs zero vanishes. Thus the local sign formulas are analytic on each side of $E=0$, with analytic continuations to that boundary.

Let $z=(A,B,D)$ and set
$$
K(q,z,E)=\bigl[J(q;A,B,D,E)-2(1-q)^3(E_+)^2\bigr]/q.
$$
Both local sign formulas for $K$ extend analytically to $q=0$. In the following rules take only the unique branches through $(A_*,B_*,1,0)$ and evaluate $J$ without analytic extension:

1. On $E\le0$, solve $K_z=0,\ K_E=0$ using the nonpositive sign formula. Keep the branch when its bias satisfies $E\le0$.
2. On $E\ge0$, solve $K_z=0,\ 4(1-q)^3 E+qK_E=0$ using the nonnegative sign formula. Keep the branch when $E\ge0$.
3. On $E=0$, solve $K_z(q,z,0)=0$ with $E$ fixed at zero and keep this branch.

In the first system the Jacobian at $q=0$ is the positive definite restriction of the singleton Hessian to the symmetric coordinates. In the second it is block triangular with the positive definite $zz$ Hessian block and scalar $4$. The third also has the invertible $zz$ block. The analytic implicit function theorem therefore gives the claimed branches. The exact value $P_{4,2,1-q}(r)$ is the smallest of their feasible values of $J$, since all global minimizers are localized, symmetric, and satisfy the corresponding stationarity conditions. The length and bias coordinates differ from their limits by $O(q)$, so $J=\kappa_4 q+O(q^2)$, including the empty-support term $2(1-q)^3(E_+)^2$.

## 5. Exact geometry on a right-hand interval

There exist $\varepsilon,q_0>0$ such that for all $r\le c\le r+\varepsilon$ and $0<q<q_0$, every minimizer for either $m=4$ or $m=5$ stores exactly four columns. Up to relabeling and an orthogonal map their representative angles, including their signs, are
$$
0,\qquad \pi+\alpha,\qquad 2\alpha,\qquad \pi+3\alpha,\qquad \alpha=\arccos c.
$$
Thus the three negative adjacent correlations are $-c$. The remaining adjacent correlation is $3c-4c^3$ and both diagonal correlations are $2c^2-1$.

For a sequence with $q\downarrow0$ and $c\downarrow r$, the optimum at $r$ supplies the same upper bound used in §1. A sufficiently small cap neighborhood stays below $\cos(\pi/5)$, so the support count and the length and bias bounds from §1 apply unchanged. Every limiting frame is feasible at $r$, and the singleton lower bound implies that the limiting parameters are exactly the ones determined in §§1–2. This localizes all minimizers uniformly near $r$ for sufficiently small positive $q$.

Use independent projective gap coordinates $(\alpha_1,\alpha_2,\alpha_3)$ near this limiting frame, with $\alpha_4=\pi-\alpha_1-\alpha_2-\alpha_3$ the gap carrying the positive adjacent pair. The adjacent correlations preserve their signs in this neighborhood. The two projective diagonals have absolute correlations near zero, so the cap does not restrict them locally. For the four adjacent pairs feasibility is equivalent to $\alpha_i\ge\alpha$, since all four gaps stay near $\pi/4$.

At optimizing parameters approaching the limit, each derivative $\partial_{\alpha_i}(L/q)$, for $i=1,2,3$, tends to the same strictly positive limit. Only the two directions of leakage of the positive pair contribute to that limit. Its normalized entry is $\cos\alpha_4$, whose derivative in any of the first three gaps is $\sin\alpha_4>0$, and its squared output on that singleton support is strictly increasing in the entry at the limiting parameters since $t_*<r$. For other singleton supports the output's squared derivative with respect to an off-diagonal coefficient is zero at the limit: the coefficient is nonpositive and the bias is nonpositive. Own singleton and empty-support terms have zero angle derivative. All multi-input terms have uniformly bounded conditional derivatives, hence contribute $O(q)$ after scaling. To verify continuity of the conditional derivatives even at a zero cross entry, an inactive-target loss is the square of a positive part, which is continuously differentiable. An active-target loss has nonzero own coefficient, so its hinge is null conditional on the other uniform inputs and differentiation follows by dominated convergence.

It follows that all three partial derivatives are positive at every minimizing parameter in a uniform rectangle $r\le c\le r+\varepsilon,\ 0<q<q_0$. Otherwise one could find a violating sequence tending to $(r,0)$. If one of the first three gaps were greater than $\alpha$, decreasing it and increasing $\alpha_4$ would be a feasible strict improvement. Hence all three are equal to $\alpha$, which gives the asserted signed geometry.

For fixed sufficiently small positive $q$, this also gives the right derivative at the jump. In the saturated angular family just identified, let $J_c(q;\theta)$ denote the loss of the four stored columns, with all eight length and bias parameters denoted by $\theta$. The exact value at $r$ uses the unique tuple $\theta_q$ from §4. Compactness and uniqueness imply that minimizing parameters for $c\downarrow r$ converge to $\theta_q$ in the labeled geometry. The difference quotient of the optimal value is squeezed between the quotients with the parameters fixed at these neighboring optima or at $\theta_q$. The derivatives in $c$ of this family are continuous by the conditional argument above. Both bounds therefore tend to $\left.\partial_c J_c(q;\theta_q)\right|_{c=r}$.

The leading coefficient of this derivative comes from the positive adjacent pair, with entry $3c-4c^3$ of derivative $-3$ at $r$. The other singleton cross derivatives are $O(q)$ before multiplying by their support probabilities, since the limiting output on them is zero and $\theta_q-\theta_*=O(q)$. Each direction of the acute leakage at the limiting parameters is $A_*^2(d-t_*)^3/(3d)$ when the normalized acute entry is $d$. Thus, for $m=4,5$,
$$
\partial_c^+ P_{m,2,1-q}(r)
=-2 A_*^2\,\frac{(r-t_*)^2(2r+t_*)}{r^2}\,q+O(q^2).
$$

## 6. Exact evaluation throughout the right-hand interval

On a possibly smaller uniform rectangle in $(c,q)$, the lengths and biases in the saturated angular family are again unique and reflection-symmetric. To see this, fix those directions and work in a small convex neighborhood of the limiting eight length and bias parameters. Split the loss by the supports of the four stored inputs. After scaling by $1/q$, the own singleton terms and the two directions of the strong positive-pair leakage have uniformly positive definite joint Hessian. At $c=r,\ q=0$ this is the Hessian from §3, since the other cross-singletons have zero second derivative on the limiting nonpositive-bias side. The own singleton integrals and the strong leakage have continuous Hessians here, so a strict positive lower bound persists.

The other singleton terms are squared inactive-target outputs $\int_0^1 (b+g x)_+^2\,dx$ with raw coefficient $g$ smooth in the lengths. For any unit parameter direction, their second derivative along a segment is bounded below almost everywhere by $-2\sup(b+gx)_+\sup\|D^2 g\|$. The squared positive part contributes a nonnegative curvature term in the first derivative of the affine input, leaving only $2(b+gx)_+$ times the second derivative of $gx$. In these other singleton terms the limiting $g$ is nonpositive and the limiting $b$ is nonpositive. Consequently their lower curvature bound can be made arbitrarily close to zero by taking a smaller neighborhood and cap interval. This estimate handles the two diagonal entries even when they approach zero.

Multi-input conditional terms have uniformly Lipschitz gradients in the lengths and biases. For an inactive target this follows directly from the squared positive part. For an active target, condition on all but its own uniform input. Its squared length stays bounded away from zero. At two different parameter points, the set of own-input values on which the preactivations have opposite signs has length at most a constant times the parameter distance, because the preactivation is affine with slope bounded away from zero. On its complement the differentiated integrands differ by at most a constant times the parameter distance, and on the exceptional interval both differentiated integrands are bounded. This proves the uniform Lipschitz bound after all the integrations. After scaling by $1/q$, the contributions of these terms to the lower curvature bound are $O(q)$. Empty supports contribute a convex function of the biases. Combining the estimates proves strict convexity, with a positive lower curvature bound for the scaled loss, in a common neighborhood of the limiting parameters for small $q$ and $c-r$.

The unique optimizer in the localized geometry is therefore fixed by the reflection. Put $d=3c-4c^3,\ p=2c^2-1$, and define $\widetilde R$ by the same formula as $R$ in §4 with four relevant inputs instead of three. The conditional probabilities are $q^{|H|}(1-q)^{4-|H|}$ and the vector $g$ consists of the own coefficient and three cross entries. For $c>r$ all four coefficients are nonzero. The exact optimal tuple $(A,B,D,E)$ is the unique solution near $(A_*,B_*,1,0)$ of $\nabla_{A,B,D,E}\widetilde J_c=0$, where
$$
\widetilde J_c(q;A,B,D,E)
= 2\widetilde R(q;A,B,d A,-c\sqrt{AD},p\sqrt{AD})
 2\widetilde R(q;D,E,-c D,-c\sqrt{AD},p\sqrt{AD}).
$$
All four coordinates are free locally and the gradient is continuous, including when a preactivation vanishes at a cube vertex. The strict convexity and localization just proved give existence and uniqueness of this root in a fixed small box. Together with §4 at $c=r$, the value throughout the rectangle is $\widetilde J_c$ for $m=4$, and $v+\widetilde J_c$ for $m=5$. At $c=r$ the zero cross entry is dropped before applying the cube formula, giving $J$. This calculation reduces the exact frontier to four scalar stationary equations, with specified support, geometry, and the unique branch selected by the limiting tuple.

## Verification and scope

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_four_line_cap.py` from the repository root. The comparison and sign checks passed under Python 3.12.14 and SymPy 1.14.0. A separate GPT-6.2 Sol review rederived the compactness, acute-pair relaxation, finite-sparsity stationarity, and right-side geometry and curvature arguments, and separately ran the verifier. The checks in the script establish the rational and algebraic signs in §§2 and 4. The localization, curvature and implicit-function arguments are classical proofs.

The surrounding [MAIS-O4 question](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O4.md) asks for all caps and all sparsities. This result gives the exact high-sparsity frontier at the four-line cap and on a right-hand interval. The earlier [Issue #63 construction](https://github.com/Math-for-AI-Safety/MAIS/issues/63) supplies a strict jump on an explicit interval. The [unconstrained pentagon candidate](https://github.com/Math-for-AI-Safety/MAIS/issues/33) also uses single-activation pair bounds and exact Bernstein inequalities, with a different configuration and global comparison. The acute-pair ratio bound and saturation argument here use the four-line cap.
