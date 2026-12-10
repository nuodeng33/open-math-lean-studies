# The global four-line angular switch near the detachment cap

Write $q=1-S$, $\alpha=\arccos c$ and use the [one-angle four-line geometry](FOUR-LINE-INTERVAL.md). There are a neighborhood of the limiting detachment cap and an activation interval $0<q<q_0$ in which the global frontier has a unique angular transition. Its cap $c_{\mathrm{loc}}(q)$ is analytic near $q=0$, with
$$
0.79828142<c_{\mathrm{loc}}(0)<0.79828144.
$$
For small positive $q$, the global minimizing branch has the distinguished angle at its upper endpoint on the lower-cap side and in the interior on the higher-cap side. The minimizer is unique up to relabeling and orthogonal transformations in this neighborhood. Its loss is $C^1$ as a function of cap at the transition and has a nonzero jump in second derivative. Increasing $q$ from zero moves the transition to a lower cap, with $-0.095392<c'_{\mathrm{loc}}(0)<-0.095389$. The same transition governs the four stored columns in the five-feature problem, since the neighborhood lies below the five-line packing cap.

## 1. Coordinates and exact singleton objective

Use $k=\tan(\alpha/2)$ and set
$$
\phi=\pi-3\alpha-2\arctan z .
$$
With the two outer gaps saturated at $\alpha$, the middle gap is $\alpha+2\arctan z$. Thus the distinguished upper endpoint is $z=0$ and the interior side is $z>0$. The positive normalized entries in the four-column path are $w=-\cos(3\alpha+2\arctan z)$ on the distinguished pair, and $p=\cos(2\alpha+2\arctan z)$ on its two diagonals. Let $s_i$ be the column norms and $t_i$ the thresholds, so the squared lengths and biases are $a_i=s_i^2$ and $-a_it_i$. Label the columns by their projective order, with positive edges $03$ of weight $w$, and $02,13$ of weight $p$.

In the neighborhood used below, all six directed positive cross entries exceed their target thresholds at input one, and $0<t_i<1$. The singleton objective is therefore the rational function
$$
F=\sum_{i=0}^3
\frac{1-a_i(1-t_i)^2(t_i+2)+a_i^2(1-t_i)^3}{3}
+\sum_{ij\in\{03,02,13\}}\ \sum_{\ell\in\{i,j\}}
\frac{(g_{ij}-a_\ell t_\ell)^3}{3g_{ij}},
$$
where $g_{ij}$ is the normalized positive entry multiplied by $s_i s_j$. Negative edges give zero singleton leakage here. The rational trigonometric formulas for $k$ and $z$ make all terms explicit. Reflection exchanges columns $0,3$ and $1,2$. On its fixed subspace write $s=(A,D,D,A)$ and $t=(T,V,V,T)$, and denote the resulting objective by $F_{\rm ref}(A,D,T,V,z,k)$.

## 2. Certified root and curvature

At $z=0$ solve the five equations
$$
(F_{{\rm ref},A},F_{{\rm ref},D},F_{{\rm ref},T},
F_{{\rm ref},V},F_{{\rm ref},z})=0
$$
in $(A,D,T,V,k)$. The [rational interval verifier](verify_four_line_local_switch.py) encloses a unique root in the box of radius $10^{-9}$ in every coordinate about
$$
(1.15765373695,\ 1.13336561298,\ 0.20464602359,\
0.15944087138,\ 0.33492233553).
$$
For the root test, with $G$ the equation vector, use $x\mapsto x-BG(x)$ where $B$ is a fixed rational approximate inverse of the central Jacobian. The verifier shows that $\|BG(x_0)\|_\infty$ is below one quarter of the box radius and that the induced infinity norm of $I-BDG$ on the box is below $1/4$. Thus the map is a contraction taking the box into itself. These bounds also imply that $B$ is invertible. All interval operations round the lower and upper endpoints outward to rationals on a $10^{-30}$ grid.

At the root, reflection symmetry and the four equations in $A,D,T,V$ imply stationarity in all eight length and bias coordinates. The verifier checks positive definiteness of the entire Hessian of $F$ in the nine coordinates $(s,t,z)$, without imposing reflection on variations. This uses interval $LDL^\top$ with strictly positive pivots throughout the root box at $z=0$. All original normalized entries are nonzero, the only variable cap inequality in this saturated family is $z\ge0$, and every cube vertex in every row lies strictly away from its hinge. The vertex test enumerates the sixteen subsets of input columns, allowing the absent coordinates. This also certifies a neighborhood with the same conditional integral chambers.

Let $y$ stand for the four reflected length and bias coordinates and let $H=F_{{\rm ref},yy}$. The verifier checks the strict Schur derivative
$$
F_{{\rm ref},zk}-F_{{\rm ref},zy}H^{-1}F_{{\rm ref},yk}>0
$$
on the same box. This is the derivative in $k$ of the angular gradient after reoptimizing the length and bias coordinates at $z=0$. The entry $H^{-1}$ is used through the same interval factorization, rather than by floating-point differencing. Reflection and full Hessian positivity imply that this is also the Schur derivative when the lengths and biases are optimized without a reflection restriction.

## 3. Local switch at positive activation probability

In the certified chamber all biases are negative. The full loss divided by $q$ admits an analytic extension across $q=0$: empty inputs give zero loss, and every nonempty support contributes a polynomial in $q$ times an analytic conditional integral. Analyticity of each such integral follows from the [truncated power cube formula](EXACT-FOUR-LINE-CAP.md#4-exact-finite-sparsity-evaluation), since all coefficients are nonzero and every relevant vertex sign is fixed. At $q=0$ the extended function equals $F$.

By positive definiteness, the eight length and bias stationarity equations near the root define a unique analytic tuple at each $(q,k,z)$. It is reflection-symmetric by uniqueness. Write $\mathcal J(q,k,z)$ for the resulting scaled loss and $\Gamma=\partial_z\mathcal J$. The Hessian Schur complement gives $\Gamma_z>0$ near the root. The checked inequality in §2 gives $\Gamma_k>0$ there. Thus $\Gamma(q,k,0)=0$ defines an analytic $k_{\rm loc}(q)$ and $c_{\rm loc}(q)=(1-k_{\rm loc}(q)^2)/(1+k_{\rm loc}(q)^2)$. The free root of $\Gamma(q,k,z)=0$ also defines an analytic branch near the transition. The constrained minimizer has $z=0$ for $k\ge k_{\rm loc}(q)$ and the strictly positive free root for $k<k_{\rm loc}(q)$. The cap decreases in $k$, giving the stated direction of the switch.

This is a local minimum for the full four-column angular problem. At the certified singleton point both projective diagonals are positive and leak in both directions. Varying either outer gap with $\phi$ and the other outer gap fixed affects precisely one of these diagonal correlations at first singleton order, with strictly positive derivative of the loss. This is the [outer-gap comparison](FOUR-LINE-INTERVAL.md#3-both-outer-gaps-saturate-at-positive-sparsity). The strict derivative persists locally for the scaled finite-$q$ loss. For configurations with either outer gap larger than $\alpha$, reducing it to $\alpha$ and increasing the middle gap is a feasible local improvement. This leaves the same one-angle family considered above. In the five-feature problem with cap in this neighborhood, the fifth column is zero by packing, and the same local calculation applies within the four-stored-column stratum.

At the transition, $\Gamma=0$ makes the cap derivatives of the two local value branches agree. For the scaled loss viewed in $k$, the second derivative of the interior branch equals the boundary branch second derivative minus $\Gamma_k^2/\Gamma_z$ at the transition, by implicit differentiation of the free angular root. This correction is strictly negative. Changing to $c$ preserves the nonzero jump because $dc/dk\ne0$ and the first derivatives agree. The actual loss jump in second derivative is obtained by multiplying the scaled jump by $q$.

## 4. Displacement and one-sided derivatives

Let $M_2(y,k,z)$ be the sum of the conditional losses over the six supports with two active inputs. Before profiling $y$, the loss divided by $q$ is $F+q(M_2-3F)+O(q^2)$. The coefficient $-3F$ comes from the singleton probability factor $(1-q)^3$. At the transition root both $F_y$ and $F_z$ vanish, so this term does not enter the derivative of the stationary system. Differentiating the profiled angular gradient at the root gives
$$
\Gamma_q=(M_2)_z-F_{zy}H^{-1}(M_2)_y,
\qquad
c'_{\mathrm{loc}}(0)=-c_k\frac{\Gamma_q}{\Gamma_k}.
$$
The verifier constructs $M_2$ from the conditional square moment and its partial derivative with respect to the own Gram entry, with the bias and other Gram entries held fixed for that partial derivative. The signs certified in §2 determine exactly which square vertices contribute. The rational enclosure of the resulting slope gives the bounds stated above.

The middle gap exceeds $\alpha$ by $2\arctan z$ on the interior side. At $(q,c)=(0,c_{\mathrm{loc}}(0))$ its one-sided opening derivative with respect to $c$ is
$$
-\frac{2\Gamma_k}{c_k\Gamma_z}\in(4.04434,4.04436).
$$
The interior-side second derivative of the scaled value minus the saturated-side second derivative is
$$
-\frac{(\Gamma_k/c_k)^2}{\Gamma_z}\in(-56.353,-56.352).
$$
Here $\Gamma_z=F_{zz}-F_{zy}H^{-1}F_{yz}$. These are bounds at $q=0$. At positive $q$, the unscaled second derivative jump divided by $q$ tends to the enclosed scaled jump as $q\downarrow0$.

## 5. Exact bias elimination for the global singleton comparison

For caps in the image of the verified $k$ interval, the verifier bounds the loss of the saturated trial point below $0.05704616$. The trial uses the fixed center values of $(A,D,T,V)$ from §2. This confines every global singleton optimizer to $0.58<a_i<3.4$ and $0\le t_i<0.46$. Indeed a row with $t_i\ge1$ costs at least $1/3$. For $0\le t<1$ its own loss is
$$
O(a,t)=\frac{t^2(3+t)}{12}
       +\frac{(1-t)^3}{3}\left(a-\frac{t+2}{2(1-t)}\right)^2 .
$$
The first term excludes $t\ge0.46$. On the remaining interval the quadratic's center is at most $123/54$ and its coefficient at least $0.54^3/3$, which excludes $a\ge3.4$. When $a\le1$, the output on the own singleton is at most $ax$, so its loss is at least $(1-a)^2/3$. This excludes $a\le0.58$.

In the one-angle family set $w=\cos\phi$, $s=\sqrt{1-c^2}$ and $p=s\sqrt{1-w^2}-cw$. The positive-diagonal result in the [outer-gap comparison](FOUR-LINE-INTERVAL.md#3-both-outer-gaps-saturate-at-positive-sparsity) permits restricting the global comparison to $p>0$. In each row let $g_j=\rho_j\sqrt{a_i a_j}$ run over the positive cross entries, with $\rho_j=w$ or $p$. Write the nonnegative magnitude of the row bias as $b=a_i t$. The row's derivative with respect to $b$, divided by $(1-t)^2$, is
$$
H_i(t)=\frac{1+t}{1-t}-a_i-\sum_j\frac{(g_j-a_i t)_+^2}{g_j(1-t)^2}.
$$
It is strictly increasing on $[0,1/2]$ throughout the length search box. To see this, differentiate:
$$
H_i'(t)=\frac{2}{(1-t)^2}\left[1-
\sum_j\frac{(g_j-a_i t)_+(g_j-a_i)}{g_j(1-t)}\right].
$$
For each positive entry, $g_j-a_i\le\rho_j^2 a_j/4$ by completing the square in $\sqrt{a_i}$. Each row is incident to at most one edge of each weight, and $w^2+p^2+2cwp=s^2$. Consequently the sum being subtracted is at most $3.4 s^2/(4\cdot0.5)<1$ for the caps here.

No global minimizer has $t_i=0$. At zero, the necessary one-sided bias derivative gives $a_i+\sum_j g_j\le1$. In particular $\sum_j g_j<0.42<a_i$. The derivative in $a_i$ with the bias held fixed is at most
$$
\frac{2(a_i-1)}{3}+\frac{2}{3a_i}\sum_j g_j^2
\le\frac{2}{3}\sum_j g_j\left(\frac{g_j}{a_i}-1\right)<0.
$$
Here the first term is the own derivative. Each positive edge contributes to two row leakages, each with derivative in the Gram entry at most $2g_j/3$, and $\partial g_j/\partial a_i=g_j/(2a_i)$. Every row has at least one positive entry. The strict inequality contradicts stationarity in $a_i$.

It follows that for every global singleton optimizer each threshold is the unique root of $H_i$ in $(0,0.46)$. Conversely, for any lengths and angle in these bounds for which all four roots exist, substituting them gives a feasible singleton configuration. Thus the exact global singleton value at these caps is the minimum of the resulting five-variable function of the four squared lengths and $w$, with only points admitting all four roots included. On each fixed clipping interval $H_i(t)=0$ becomes quadratic after multiplication by $(1-t)^2$. The roots can also be bracketed by their monotonicity without assuming a clipping pattern or reflection symmetry.

## 6. Global localization and the finite-sparsity frontier

The [global interval verifier](verify_four_line_global_localization.cjs) covers the search box from §5, with $c\in[0.79828142,0.79828144]$. The angular coordinate satisfies $3c-4c^3\le w<\sqrt{1-c^2}$, by the saturated endpoint and $p>0$. The verifier bisects only $(a_0,a_1,a_2,a_3,w)$. On each box it encloses the bias roots using strict increase in $t$ and the fact that
$$
(1-t)^2 H_i(t)=1-t^2-a_i\left((1-t)^2+\sum_j\frac{(u_j-t)_+^2}{u_j}\right),
\qquad u_j=g_j/a_i ,
$$
decreases in $a_i$ and the independent positive ratios $u_j$. When a ratio is zero, its summand is defined to be zero. Each bias enclosure is valid even when some leakage changes clipping status within the box.

A box is discarded if it cannot contain four such roots, if its lower loss bound exceeds the trial loss ceiling, or if an interval first-order condition fails. The length and threshold derivatives must vanish. For the increasing angular coordinate $w$, the derivative must be nonnegative at the saturated lower endpoint and must vanish above it. The positive-diagonal result excludes the other angular endpoint for a minimizer. The two loss bounds use direct substitution of intervals, and the value at the coordinate midpoint plus an interval mean-value bound. The latter uses the gradient in all nine coordinates on the Cartesian box before restricting to the profiled thresholds. For this purpose the leakage is extended by zero to nonpositive cross entries, with continuous first derivatives on the stated nonnegative-bias-magnitude domain.

The verifier pads each binary64 endpoint after the elementary arithmetic operations. The padding exceeds the rounding error also at small or cancelling results. Every proposed square-root enclosure is checked by outward squaring. The bisection covers the whole search domain because its children share the same computed midpoint. The verifier closes the cover with every box that can contain a minimizer inside
$$
\begin{aligned}
a_0,a_3&\in[1.338,1.342],& a_1,a_2&\in[1.283,1.287],\
t_0,t_3&\in[0.203,0.206],& t_1,t_2&\in[0.158,0.161],&
w&\le0.3615 .
\end{aligned}
$$
The [rational verifier](verify_four_line_local_switch.py) converts this to a convex box in the norm, threshold and $z$ coordinates. For the angle, $w$ increases with $z$ on the feasible angular interval and the checked value at $z=0.0009$ is strictly above $0.3615$. The rational check proves that all positive cross entries are above their thresholds throughout that convex box and that the full nine-variable Hessian of $F$ is positive definite there. In particular, at the transition cap for $q=0$ the stationary tuple of §2 is the unique global singleton minimizer in the labeled coordinates. The argument compares arbitrary lengths and thresholds before obtaining reflection symmetry.

For $q\downarrow0$ and $c\to c_{\mathrm{loc}}(0)$, the uniform expansion and compactness in the [four-line reduction](FOUR-LINE-INTERVAL.md#2-exact-leading-reduction-and-the-next-jump) put every cluster point of global optima at this unique singleton tuple, after labeling and fixing overall orientation. Therefore a uniform two-parameter neighborhood has all global optima within the strict local comparison of §3. The minimizing branch and the second-derivative jump computed there are consequently those of the global value. In the five-feature problem the fifth column is zero and its separate mean-bias loss is independent of $c$, so it has no effect on the transition or the cap derivative jump.

Run `python -B NeuralNetworkResearch/MAIS-O4/verify_four_line_local_switch.py` from the repository root. Run `node NeuralNetworkResearch/MAIS-O4/verify_four_line_global_localization.cjs` from the same directory. Together they check the interval root, Schur and one-sided derivatives, vertex signs, trial loss, global localization, and Hessian on the localization box.
