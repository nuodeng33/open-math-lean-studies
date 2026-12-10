# Finite-sparsity sign selection and an algebraic phase test for O51

Let \(q=1-S\), \(0<S<1\), \(I,\lambda>0\). Each coordinate has law \(S\delta_0+q\,\mathrm{Unif}[0,1]\), independently. Write \(\mu=q/2\), \(v=q/3-\mu^2\), \(B=\min(1,I)v\), and \(C=(1+I)q/3\). The best pure energy is \(B\). Its networks store a feature of largest importance with weight of magnitude one and bias zero. The other weight is zero and its bias is \(\mu\). At \(I=1\) either axis works. This is the freely biased, tied model in [A4, Example 6.1](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/agendas/A4/MAIS-A4.tex#L505).

**Results.** Every mixed global minimizer has opposite signs. When \(I\ne1\), every mixed global minimizer has unequal magnitudes for every \(0<S<1,\lambda>0\). Mixed storage wins at the finite point \((I,S,\lambda)=(1/4,99/100,1/2400)\). At \((1,1/10000,1/32768)\) every optimizer also stores both features with unequal magnitudes despite their equal importances, so exchanging labels gives distinct optimal geometries. Thus the literal three-geometry partition in [O51](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O51.md) omits a phase. Section 2 proves first-order mixed-to-pure transitions on explicit sparse and dense parameter ranges. Sections 3–4 give a finite polynomial-root criterion for the corrected geometry, optimal loss, pure threshold and ties. This is an algorithmic description of the surface. Its determinant lists can be large, and a simplified formula for the controlling root across the \((I,S)\) plane is still missing.

For fixed rational parameters, the [exact phase query tool](PHASE-QUERY.md) implements the polynomial sign tests with Z3 and adds variance bounds and independently checked rational trials. Its [recorded queries](PHASE-QUERY-RUNS.txt) include exact mixed and pure decisions and a proved threshold bracket.

## 1. Sign theorem

Fix an own Gram entry \(a>0\) and a nuisance magnitude \(c>0\). Integrating out the target coordinate gives
\[
 F(z)=\mathbb E\!\left[(X-(aX+z)_+)^2\right] .
\]
For the positive cross entry, with bias \(b\), the row risk is
\[
 J_+(b)=S F(b)+\frac q c\int_b^{b+c}F(z)\,dz .
\]
For the negative cross entry with bias \(d\), it is \(J_-(d)=S F(d)+(q/c)\int_{d-c}^{d}F\). Both have a minimum. Indeed \(F=q/3\) on \(z\le-a\), and \(F(z)\to\infty\) as \(z\to\infty\). Choosing an interval whose right edge is just above \(-a\) yields a strict improvement on an entirely dead row.

**Row comparison.** At any minimizing bias \(b\) of \(J_+\), some \(d\) satisfies \(J_-(d)\le J_+(b)\). If \(b<0\) the inequality can be made strict.

Direct integration gives the continuous derivative
\[
 F'(z)=
 \begin{cases}
 0,&z\le-a,\\
 q(1-u)[a-1-(a+1)u],\quad u=-z/a,&-a<z<0,\\
 2z+q(a-1),& z\ge0 .
 \end{cases}
\]
Thus \(F\) decreases strictly after \(-a\) up to its unique finite minimizer \(m\), then increases strictly. On \((-a,0)\), \(F''=2q[1+(a+1)z/a^2]\) is strictly increasing. At zero \(F''\) jumps from \(2q\) to 2, then stays constant. In particular \(F'\) is convex on \([-a,\infty)\), and \(F''\ge0\) almost everywhere to the right of \(m\). The constant left tail need not obey this convexity.

Put \(\Delta=F(b+c)-F(b)\). Stationarity gives \(S F'(b)+q\Delta/c=0\).

* If \(\Delta<0\), reverse the interval with \(d=b+c\). The atom alone strictly improves.
* If \(\Delta=0\), then \(F'(b)=0\). The possibility \(b=m\) contradicts equal endpoint values. The remaining possibility is \(b\le-a\); an entirely dead interval was excluded above. Thus \(b+c>m\), \(F(b+c)=q/3\) and \(F'(b+c)>0\). Reversal has the same cost and \(J_-'(b+c)=S F'(b+c)>0\), so moving its right endpoint slightly left strictly improves.
* If \(\Delta>0\), then \(-a<b<m\). Let \(r>m\) be the point satisfying \(F(r)=F(b)\). It lies before \(b+c\). The trapezoid inequality for the convex function \(F'\) yields \(0=\int_b^r F'\le(r-b)[F'(b)+F'(r)]/2\). If \(b<0\) this is strict, since \(F'\) is strictly convex on a subinterval. For \(z\ge0\) the function \(F'(r+z)+F'(b-z)\) is nondecreasing: its derivative, wherever defined, is \(F''(r+z)-F''(b-z)\ge0\). Until \(b-z=-a\) use the monotonicity of \(F''\) on \((-a,\infty)\); beyond that point use \(F''(b-z)=0\) and \(r>m\). Hence \(F(r+z)\ge F(b-z)\), strictly for \(z>0\) if \(b<0\). The new interval \([r-c,r]\) and the old one \([b,b+c]\) contain \([b,r]\) in common. The outside pieces have the same length \(b+c-r\) and compare by the just-proved inequality. The atoms have equal cost. This proves the claim with \(d=r\).

Now flip one weight, preserving both own slopes, \(|w_1w_2|\) and the penalty. Choose the improved bias separately in each row. If any bias of a putative positive-cross optimum is negative, the objective strictly decreases. If both biases are nonnegative, the predictor is affine on the entire square, with linear part \(G=w^\top w\) of rank one. For any intercept the sum of the two unweighted row errors is at least \(v\|\mathrm{Id}-G\|_F^2\ge v\), since \(G\) annihilates a unit vector. The weighted loss is at least \(B\), and the positive penalty strictly exceeds the energy of a best pure network. This excludes every same-sign mixed optimum.

### Balanced mixed storage requires equal importance

Suppose a global minimizer has squared magnitudes \(w_1^2=w_2^2=s>0\). By the sign theorem its cross entry is \(-s\). At fixed weights the two row losses are the same function of their own bias, by exchange of the two identically distributed features. Each bias minimizes that function separately. Replacing both by any one minimizing bias \(b\) preserves global optimality. Write \(H=(sX-sY+b)_+\), \(A=\{sX-sY+b>0\}\), \(e=H-X\).

Vary the squared weights as \(s e^u,s e^{-u}\), keeping the biases fixed. The cross entry and the penalty are constant. The objective derivative at \(u=0\) is \(2s(1-I)\mathbb E[eX\mathbf1_A]\), which must vanish. The only atom possibly on the switching line is the origin, where \(X=0\), and the uniform components give that line zero mass. Bounded convergence therefore justifies the derivative.

If \(I\ne1\), this forces \(\mathbb E[eX\mathbf1_A]=0\). Now multiply both weights by \(\sqrt{\rho}\) and both biases by \(\rho>0\). Each output scales by \(\rho\) and the penalty by \(\rho^2\). Since \(H=0\) off \(A\),
\[
\left.\frac{dE}{d\rho}\right|_{\rho=1}
=2(1+I)\mathbb E[e H]+4\lambda s^2
=2(1+I)\mathbb E[e^2\mathbf1_A]+4\lambda s^2>0 .
\]
Decreasing \(\rho\) strictly improves the objective, a contradiction. Thus for \(I\ne1\) the literal \(w_2=-w_1\ne0\) phase is absent at every positive penalty. The threshold for disappearance of all mixed storage can nevertheless be strictly positive there, as the sparse result below shows.

### An explicit region with zero critical penalty

If \(\min(I,1/I)\le q^2/(64v)\), every global minimizer stores only the more important feature for **every** \(\lambda\ge0\). Thus \(\lambda_{\rm pure}=0\) throughout this region.

By swapping labels and dividing the objective by \(I\) when needed, take \(I\le q^2/(64v)\le3/16\). Suppose a network has energy \(\le Iv\). Put \(a=w_1^2,\ b=w_2^2,\ c=|w_1w_2|\). From \(L_1\ge v(1-a)_+^2\) we obtain \(a\ge1-\sqrt I>1/2\). On the event that both inputs are drawn from the uniform law, each fixed value \(x\) of the first input faces a nuisance term of range \(c\). Optimizing an unrestricted intercept separately for each \(x\) gives \(L_1\ge q^2H(c)\), with \(H\) nondecreasing and \(H(c)=c^2/12-c^3/48\) for \(0\le c\le2\). This is the [integrated nuisance bound from O45, §2](../MAIS-O45/OVERCOMPLETE-TRANSFER.md). If \(c\ge1\), then \(L_1\ge q^2/16>Iv\), so \(c<1\). Hence \(H(c)\ge c^2/16\). The second row satisfies \(L_2\ge v(1-2b)\) by the conditional variance estimate. Combining gives
\[
 E\ge Iv+b\left(\frac{q^2a}{16}-2Iv\right).
\]
Since \(a>1/2\) and \(Iv\le q^2/64\), the coefficient is positive. Thus \(b=0\) and exact reconstruction of the more important feature is forced. All signs and all biases were allowed in the bound.

## 2. A rational certificate for unequal magnitudes

Take \(I=1/4,\ q=1/100,\ r=3\lambda/q=1/8\). In the normalization \(3E/q\), choose opposite weights of squared lengths \(A=14/15,\ D=8/15\), with both biases zero. On singleton inputs the non-target output vanishes, and on the two-active event each output lies between zero and its own input. Consequently
\[
 \frac{3E_{\rm trial}}q
 \le (1-A)^2+I(1-D)^2+2rAD+q(1+I)
 =\frac{11}{60}+\frac1{80}=\frac{47}{240}.
\]
For an equal-magnitude candidate write \(x=\min(w_1^2,1)\). The conditional variance estimate of [ChengXinbu, §1](https://github.com/Math-for-AI-Safety/MAIS/issues/37) gives \(L_i\ge v(1-x)^2\) for any biases. Since \(3v/q=397/400\), the scaled energy is at least
\[
 \frac{397}{400}\min_{0\le x\le1}\left[\frac54(1-x)^2+\frac14x^2\right]
 =\frac{397}{1920}>\frac{47}{240}.
\]
The best pure scaled energy is \(397/1600\). Global attainment holds for \(\lambda>0\): a bounded-energy sequence with one squared weight escaping has the other squared weight tend to zero and the cross entry bounded. The escaping row's outputs vanish on \(X\le1-\epsilon\) for all sufficiently large indices, as a positive output there would force unbounded error on \(X\ge1-\epsilon/2\) using the bounded cross entry. Its limiting row error is at least \(q/3\). The other row costs at least \(v-o(1)\) by the conditional variance bound. This exceeds \(B\) after weighting. Along bounded-weight minimizing sequences the atom at the origin bounds positive biases, and clamping a negative bias where the entire row is dead preserves every prediction. Compactness gives attainment. Together with §1 the two strict gaps certify the geometry, including throughout an open neighborhood by continuity of the explicit trial and of the two lower bounds.

### A first-order transition at finite sparsity

Let \(m=\min(1,I)\), \(\kappa=m/\max(1,I)\), and
\[
 q_0(I)=\frac{m}{(4-\kappa)(1+I+3m/4)} .
\]
For every \(0<q<q_0(I)\), the threshold at which pure storage first becomes globally optimal satisfies
\[
 \frac{mq}{6}<\lambda_{\rm pure}<B.
\]
At this threshold pure and opposite-sign mixed minimizers coexist. As \(\lambda\) increases to \(\lambda_{\rm pure}\) from below, the penalty \(R\) of *every* global minimizer is bounded away from zero. If \(V(\lambda)\) denotes the optimal objective, \(V'_-(\lambda_{\rm pure})>0=V'_+(\lambda_{\rm pure})\).

To see this, put \(r=m/2\), \(\lambda_0=rq/3\). Minimize the quadratic \(f=(1-A)^2+I(1-D)^2+2rAD\). Its positive definite Hessian gives \(A=I(1-r)/(I-r^2)\), \(D=(I-r)/(I-r^2)\), both in \((0,1)\). Substitution gives \(m-\min f=m/(4-\kappa)\). As in the preceding witness, the corresponding opposite weights and zero biases have scaled energy at most \(\min f+q(1+I)\). The condition \(q<q_0(I)\) makes this strictly less than \(3B/q=m(1-3q/4)\). Strict improvement persists slightly above \(\lambda_0\), giving the lower threshold bound. The strict upper bound follows from the earlier [weighted margin theorem](WEIGHTED-BOUNDARY.md).

Since \(2\lambda_0=mq/3>B\), the [local quadratic expansion at a best pure point](PROOF.md) is positive definite already at \(\lambda_0\): its optimized cross-direction coefficient is bounded below by \(2\lambda_0-B>0\), and the zero-cross directions have a strictly positive quadratic cost. This holds at each of the finitely many best pure points, using exchange of labels if necessary. Choose their fixed neighborhoods where all other networks have objective \(>B\) at \(\lambda_0\). They retain that strict inequality at every \(\lambda\ge\lambda_0\).

Take \(\lambda_j\uparrow\lambda_{\rm pure}\), \(\lambda_j>\lambda_0\), with global minimizers of energy \(<B\). Their weights stay bounded by the preceding escape proof, which uses only the common lower bound \(\lambda_0>0\). Any row of a network of energy \(\le B\) must fire somewhere, since a dead row alone costs its importance times \(q/3>B\). Hence its bias is also bounded below when weights are bounded, and the origin bounds it above. A subsequence converges outside the chosen pure neighborhoods. Every limiting network has energy \(\le B\) at \(\lambda_{\rm pure}\), where \(B\) is the global minimum by openness of strict improvement. Hence its weights are mixed. The same compactness argument applied to a sequence with \(R\to0\) proves uniform separation from zero for all near-threshold minimizers from below. Finally choose any mixed threshold optimizer with \(R_*>0\). Its own affine energy line gives \(V(\lambda_{\rm pure}-\delta)\le B-\delta R_*\), while \(V\) is constant to the right. Concavity of \(V\), as an infimum of affine functions, gives the one-sided derivatives and the claimed kink.

### Equal-importance symmetry breaking near the dense endpoint

When \(I=1\), put
\[
 \delta(q)=\frac{3q^2(2-3q/2)^4}{3200}.
\]
For every \(S\in(0,1)\), mixed storage beats pure whenever \(0<\lambda<25\delta(q)/8\). Moreover if
\[
 \frac{qS}{3}+\frac{8\lambda}{25}<\delta(q),
\]
then **every** global optimizer has unequal magnitudes. This conclusion at equal importances concerns symmetry breaking by the optimum itself.

Take \(w=(2,-1)/\sqrt5\), \(b=(3\mu/5,6\mu/5)\). Before ReLU this is the orthogonal projection onto the line of direction \(w\) through the data mean. Since the covariance is \(v\,\mathrm{Id}\), its summed squared error is \(v\). Coordinatewise clipping to the nonnegative orthant can only lower the error. In the two-uniform event the first preactivation is \(\ell=(4x-d)/5\), where \(d=2y-3q/2\). For \(y>3q/4\) it is negative on \(0\le x<d/4\). The error reduction on this strip integrates exactly to
\[
 \int_0^{d/4}(\ell^2-2x\ell)\,dx=\frac{3d^3}{400},\qquad
 q^2\int_{3q/4}^{1}\frac{3d^3}{400}\,dy=\delta(q).
\]
Thus the trial energy is at most \(v-\delta(q)+8\lambda/25\). This proves, in particular, \(\lambda_{\rm pure}(1,S)\ge25\delta(q)/8\ge3q^2/16384>0\) for every sparsity. A projection-and-clipping gain in the dense limit was already established in [issue 37](https://github.com/Math-for-AI-Safety/MAIS/issues/37), and a centered positive-cross projection for every \(0<S<1\) appears in [O45, §1](../MAIS-O45/OVERCOMPLETE-TRANSFER.md). Here the explicit integrated gain of an opposite-cross trial permits comparison with the entire equal-magnitude class.

On the two-uniform event both outputs of a balanced opposite-sign network are functions of \(Z=X-Y\). On each line segment \(X-Y=Z\) the conditional law is uniform, with conditional means \((1+Z)/2,(1-Z)/2\). The minimum summed mean-squared error among *all* functions of \(Z\) is \(1/12\): the two targets have total variance \(1/6\), and the two conditional means have total variance \(\operatorname{Var}(Z)/2=1/12\). Hence every balanced opposite network has full energy at least \(q^2/12\). Since \(v-q^2/12=qS/3\), the displayed strict inequality rules out this entire geometry as well as pure storage. Section 1 rules out positive cross entries. For example \(S=1/10000\) and \(\lambda=1/32768\) satisfy this condition already with the smaller bound \(3q^2/51200\) in place of \(\delta(q)\). Both strict gaps persist under small changes of \(q,\lambda\). Exchanging the labels produces distinct optimal tilt ratios \(t,1/t\).

There is also a dense region with a first-order disappearance of superposition as \(\lambda\) increases. For \(I=1\) both optimized curvature coefficients \(H_\pm\) in the [local calculation](PROOF.md) are at least \(qv\), so each pure axis is a strict local minimum whenever \(\lambda>Sv/2\). If \(Sv/2<25\delta(q)/8\), choose any penalty strictly between these bounds. Its mixed trial beats both pure points although each is a strict local minimum. The compactness and concavity argument just above gives coexistence and a positive jump in \(R\) at the higher global threshold. This condition holds throughout \(0<S\le1/400\), since \(v\le1/9\) and \(3(399/400)^2/16384>1/7200\).

## 3. The two normalized moments

For mixed weights of opposite signs put \(t=|w_2/w_1|>0,\ s=w_1^2>0,\ h=b_1/s,\ k=b_2/(st)\). Set \(H=(X-tY+h)_+\), \(J=(tY-X+k)_+\). The outputs are \(sH,stJ\). Write
\[
 M=\mathbb E[XH]+It\,\mathbb E[YJ],\qquad D=\mathbb E[H^2]+It^2\,\mathbb E[J^2].
\]
Then \(E=C-2sM+s^2(D+2\lambda t^2)\). Any competitive mixed network has \(M>0\), so its unique optimal scale is \(s=M/(D+2\lambda t^2)\) and its energy is \(C-M^2/(D+2\lambda t^2)\).

Here are explicit polynomials for all moments. In the following formula \([u]^j=u_+^j\), \(\Delta_a f(z)=f(z+a)-f(z)\), and \(g<0<a\):
\[
 T(a,g,z)= S^2[z]^2
 +\frac{Sq}{3}\left(\frac{\Delta_a[z]^3}{a}+\frac{\Delta_g[z]^3}{g}\right)
 +\frac{q^2}{12ag}\Delta_a\Delta_g[z]^4 .
\]
Integrating the atom, the two edges and the square gives \(T=\mathbb E[(aX+gY+z)_+^2]\). Put \(U=\tfrac12\partial_a T\), differentiating while \(g,z\) stay fixed. Dominated differentiation gives \(U=\mathbb E[X(aX+gY+z)_+]\), including when a corner preactivation is zero. Thus
\[
 P=24t\{U(1,-t,h)+It\,U(t,-1,k)\},\qquad
 Q=24t\{T(1,-t,h)+It^2\,T(t,-1,k)\}.
\]
The only corner levels for \(h\) are \(-1,0,t-1,t\); those for \(k\) are \(-t,0,1-t,1\). Split \(t\) into \((0,1),\{1\},(1,\infty)\). Within each split, select one intervening interval, exterior ray, or point for each bias. All endpoint orders are fixed. Each positive-part power is now either the displayed power or zero. On every such face \(P=24tM\) and \(Q=24tD\) are polynomials of total degree at most four and six, respectively, in \(t,h,k\). For the second-row derivative \(t^2\partial_a T(t,-1,k)\) clears the possible \(a^{-2}\) denominator. The other denominators have at most one power of \(t\) after the displayed prefactors. These observations also apply to lower-dimensional faces.

For a gain level \(z>0\), relative to the zero predictor of cost \(C\), define
\[
 G_z=P^2-24zt\,\big(Q+48\lambda t^3\big).
\]
On this face the best mixed energy is below \(C-z\) at a given \((t,h,k)\) exactly when \(G_z>0\); equality means \(G_z=0\). At equality \(P>0\) because \(z,\lambda,t>0\) and \(M\ge0\). The frontiers are therefore obtained from degree-eight polynomials with linear face inequalities. In particular these formulae distinguish \(t=1\) from \(t\ne1\).

**Degree-seven test for the literal balanced branch.** At \(t=1\) and fixed \(s\), both row bias problems minimize the same function \(s^2T(1,-1,h)-2sU(1,-1,h)\), up to the positive importance multiplier. An optimal balanced representative can therefore use \(k=h\). With \(T=T(1,-1,h)\), \(U=U(1,-1,h)\), its best gain is the largest value of
\[
 \frac{(1+I)^2U^2}{(1+I)T+2\lambda}
\]
among the corners \(h=-1,0,1\), the real roots in their respective intervals of
\[
 2U'[(1+I)T+2\lambda]-(1+I)U T'=0,
\]
and the two limits at infinity. This polynomial has degree at most seven on each interval. When it vanishes identically the gain is constant there and one sample suffices. The left limit is zero and the right limit is \((1+I)\mu^2<K\), so neither can win against pure storage. This inexpensive test computes the best attainable balanced value whenever that class competes globally. The tilt comparison with all other geometries still uses §4.

## 4. A root selector for the threshold and all ties

The following construction specifies which real roots to use. It handles roots of positive multiplicity, parameter degeneracies, open faces, unbounded biases and a supremum approached only as \(t\) tends to zero or infinity. In particular taking the resultant of the unconstrained interior stationary equations alone is insufficient.

**Pure threshold.** Fix \(I,S\), put \(K=C-B>0\), and use the variable \(u=\lambda\). For each face use its linear boundaries and
\[
 p(u,t,h,k)=P^2-24Kt\,Q-1152K u t^4.
\]
Include \(u\) and \(u-B\) as base polynomials. Use the root procedure below in the order \(k,h,t\) to obtain sections and open intervals on the \(u\)-line, retaining a sample over each section and interval on every face. Mark a base cell if at least one point in its lifted stack satisfies the face signs and \(p>0\), meaning that the lifted *cell sample* satisfies those tests. Pool all faces, refining their one-dimensional partitions by the union of their root lists. If the strict mark is empty on \(0<u<B\), set \(\lambda_{\rm pure}=0\). Otherwise let \(\lambda_{\rm pure}\) be the largest right endpoint of any strictly marked interval there. This root selection uses only arithmetic, comparisons and univariate real roots. A bound on every univariate degree is \(2^{31}\); it is deliberately coarse.

To prove the rule, the marked positive penalties form an open downward-closed set: a single mixed competitor yields a strict affine inequality in the penalty, and its slope is positive. Conversely §1 excludes a better positive-cross *global minimizer*, so attainment translates any strict improvement into an opposite-sign strict competitor. At and above \(B\) the variance inequality rules out strict improvement; [the equality and margin proof](WEIGHTED-BOUNDARY.md) in fact puts the upper endpoint strictly below \(B\). For \(0<\lambda<\lambda_{\rm pure}\) all global minimizers are mixed and opposite. For \(\lambda>\lambda_{\rm pure}\) only best pure networks minimize: a mixed tie would beat pure at a slightly lower positive penalty above the threshold. At the positive threshold pure always minimizes. A mixed tie occurs exactly when at that base section some lifted cell on a mixed face has \(p=0\). This last test distinguishes an approached endpoint from an attained tie.

**Geometry and task loss at any positive penalty.** Fix \(\lambda\), run the same selector with \(u=z\), the polynomial \(p=P^2-24ut(Q+48\lambda t^3)\), and base boundaries \(u-K,u-C\). Take \(z_*\) to be the larger of \(K\) and the upper endpoints of strict-marked intervals in \(K<u<C\) (use \(K\) when none exist). The optimal energy is \(C-z_*\). At \(u=z_*\), retain all lifted cells on which \(p=0\) and the face conditions hold. Each gives mixed minimizers by
\[
 s=\frac{P}{Q+48\lambda t^3},\quad
 (w_1,w_2)=\pm(\sqrt s,-t\sqrt s),\quad
 (b_1,b_2)=(sh,stk).
\]
Their individual task losses are \(C-z_*-2\lambda s^2t^2\). The retained tilt face gives equal magnitude, larger first magnitude, or larger second magnitude. Add the best pure networks exactly when \(z_*=K\). This gives a tie-inclusive phase membership test even if several tilt faces maximize. The monotone surface above is the disappearance of *all* superposition. For the literal \(w_2=-w_1\), select just the \(t=1\) winning cells. The rational point in §2 explains why this distinction is necessary.

**Univariate construction.** The details below give one self-contained finite implementation of the root operation. The coefficient field is generated by the fixed inputs. For arbitrary real inputs comparisons in this ordered field are understood; for rational or real-algebraic inputs all sign and root operations are effective with real-algebraic arithmetic.

1. For each face take \(p\), its linear face boundaries and the stated base boundaries. Eliminate the last variable \(x\) of a polynomial list as follows. Retain all coefficients in \(x\) and polynomials already independent of \(x\). For each pair of distinct list polynomials include all square minors of the Sylvester matrices of their possible positive-degree truncations in \(x\) (retain coefficients through every possible leading degree). For each such truncation \(f\) also include the minors of \(\mathrm{Syl}(f,f')\) when its degree is at least two. Discard identically zero polynomials. Repeat for \(x=k,h,t\). The polynomial \(p\) and all boundaries have total degree \(\le8\) in \((u,t,h,k)\). A projection of degree \(d\) uses matrices of size at most \(2d\) with entries of degree at most \(d\), hence yields degree at most \(2d^2\). Three projections give \(8\mapsto128\mapsto32768\mapsto2^{31}\).
2. Isolate and order the real roots of all resulting nonzero univariate polynomials. Take one sample on each point, between consecutive points and on the two exterior rays. Lift back successively in \(t,h,k\). At each sample, specialize the corresponding original level's polynomials, ignore identically zero specializations and split by all distinct real roots exactly as on the base. Keep a sample in every cell. Tests of \(p>0\) or \(p=0\) with the face inequalities use only its sign at those samples. If partitions from separate faces have been refined, sample the refined base cells and lift again over them.
3. For justification, consider a connected base cell on which all projection polynomials have constant sign. Coefficients fix the effective degrees, including zero specializations. The ranks of the Sylvester matrices fix the degrees of \(\gcd(f,f')\) and pairwise gcds. Each non-nullified polynomial thus has a constant number of distinct complex roots, locally continuous with fixed multiplicities: disjoint small disks around the roots retain the same total multiplicities, and root splitting would increase the number of distinct roots. Conjugation then fixes the number of real roots. The pairwise gcd degrees prevent their ordered real sections from crossing or changing coincidence. Indeed close to a base point previously distinct root disks stay disjoint, and losing a coincidence would decrease the gcd degree there. Nullified polynomials vanish identically throughout the stack by their coefficient tests. Ordered real-root sections and the open sectors between them consequently give connected cells with invariant signs, including the two unbounded sectors. This proves the lifting claim inductively. All labels assigned by the selector are uniform on their base cell.

For locating attained optima more economically, on a relative open affine face one may first solve \(2(\partial_jP)H-P\,\partial_jH=0\) for its free coordinates, where \(H=t(Q+48\lambda t^3)\), \(P>0\) and derivatives include the substitutions defining that face. These come from differentiating \(P^2/H\). They have degree at most ten in the three free spatial variables at fixed \(\lambda\). Their attained critical values are finite on each face: a semialgebraic critical set has finitely many path components with piecewise smooth paths, and the objective is constant along each. The root selector above also handles non-isolated critical sets and supplies the global comparisons.

The sparse limiting diagram and the previous strict pure-storage margin were reported in [issue 65](https://github.com/Math-for-AI-Safety/MAIS/issues/65). The singleton mechanism appears in [Elhage et al.](https://transformer-circuits.pub/2022/toy_model/index.html#superposition-as-a-phase-change). The new sign comparison integrates both the nuisance atom and its continuous component at finite sparsity. The unequal-importance witness uses the earlier [sparse reduction](SPARSE-PHASE-LIMIT.md) and its [conditional-variance refinement](PHASE-REVIEW.md). The [exact checker](verify_global_structure.py) compares the two closed moment formulas to independent rational polygon quadrature on 150 inputs, and checks the sparse gaps, both finite witnesses and the dense clipping integral. These are classical AI-assisted derivations. The full determinant decomposition has not been run or independently formalized.
