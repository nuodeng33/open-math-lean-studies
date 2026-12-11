# An explicit sparse unit cap with one excess feature

The [extended comparison](#extension-to-the-larger-activation-interval) proves the same result through \(q=1/(2000m^2)\) with an explicit loss gap at every smaller cap.

Let \(m=n+1\ge3\), \(q=1-S\), and use the tied ReLU model with independent sparse-uniform coordinates. For
\[
0<q\le\frac{1}{20000m^2},
\]
every unconstrained optimizer has one antipodal pair and \(m-2\) singleton columns on mutually orthogonal axes. Each singleton has unit length and zero bias. In particular
\[
c^*(m,m-1,1-q)=1,\qquad P_{m,m-1,1-q}(1)=F_2(1-q),
\]
where \(F_2\) is the unrestricted one-axis two-feature value. This improves the explicit \(10^{-29}m^{-14}\) range in the [general sparse block proof](HIGH-SPARSITY-CRITICAL-CAP.md). For \(m=3\) the [three-feature calculation](EXPLICIT-THREE-FEATURE-CRITICAL-CAP.md) gives the stronger \(q\le1/200\).

## Joint singleton and pair localization

Write \(a_i=G_{ii}\), \(g_{ij}=G_{ij}\) and \(b_i\) for the Gram entries and biases. Work on the sublevel \(L\le q^2/3\), which contains the unit antipodal pair with orthogonal unit singletons. Let \(U_i\) denote the integrated own-row squared error on singleton support \(i\), and let \(C_{ij}=\int_0^1(g_{ij}x+b_i)_+^2\,dx\) denote the row-\(i\) loss on singleton support \(j\ne i\). Set
\[
D=\sum_i U_i+\sum_{i\ne j}C_{ij}.
\]
The singleton contribution is \(qS^{m-1}D\). Let \(T\) be the sum over the unordered pairs of the integrated losses of their two active rows. Then
\[
q S^{m-1}D+q^2 S^{m-2}T\le q^2/3,\qquad
S^{m-1}\ge1-mq\ge59999/60000 .
\tag{1}
\]

In each of \([1/8,1/4]\) and \([3/4,7/8]\), pick a point with own-row residual at most \(\sqrt{8U_i}\le(5/3)\sqrt q\) in magnitude. Both predictions are positive. Subtracting the affine residuals, then using the first point to bound the intercept, gives
\[
\frac{123}{125}\le a_i\le\frac{127}{125},\qquad
|b_i|\le\frac1{125}.
\tag{2}
\]
Here \((5/3)\sqrt q<1/250\). Set \(Q_i=(a_i-1)^2/3+(a_i-1)b_i+b_i^2\). The same lower-end clipping integral as in the [three-feature proof](EXPLICIT-THREE-FEATURE-CRITICAL-CAP.md#1-localization-using-the-singleton-budget) gives \(U_i=Q_i+ (a_i+1)\min(b_i,0)^3/(3a_i^2)\). Since the cubic coefficient is at most \(3/4\) and \(Q_i\ge b_i^2/4\), one has \(U_i\ge(97/100)Q_i\). The bounds \(Q_i\ge b_i^2/4\) and \(Q_i\ge (a_i-1)^2/12\) give
\[
|b_i|\le(21/10)\sqrt{U_i},\qquad
\|(a_i-1)_i\|_2\le(18/5)\sqrt D .
\]

Let \(G_+\) be the positive off-diagonal part of \(G\). The pointwise inequality \(g_{ij,+}x\le(g_{ij}x+b_i)_++|b_i|\) for positive entries, and the trivial norm bound for nonpositive entries, give
\[
\|G_+\|_F^2\le3\sum_{i\ne j}(\sqrt{C_{ij}}+|b_i|)^2
\le3\big[1+(m-1)(21/10)^2\big] D .
\]
In particular \(\|G_+\|_F\le(37/10)\sqrt{mD}\). Normalize the Gram to unit diagonal, writing it as \(I-H+P\) with \(H,P\) entrywise nonnegative and zero diagonal. Then \(\|P\|_F\le(19/5)\sqrt{mD}\). If \(\rho\) is the top eigenvalue of \(H\), positive semidefiniteness and a unit null vector of the normalized Gram give \(|\rho-1|\le\|P\|_{\rm op}\). From (1), \(\sqrt{mD}<1/420\), so \(\rho>0\) and \(|\rho-1|<1/110\).

Define \(\widetilde H=H/\rho\), \(F=\sum_{i<j}\tilde h_{ij}^2(2-\tilde h_{ij})\) and \(Z=\sqrt{F/3}\). Its entries are in \([0,1]\) by the two-by-two Rayleigh bound, and
\[
\|\widetilde H\|_F^2=2\sum_{i<j}\tilde h_{ij}^2\le2F .
\]
The ideal preactivation on directed pair \(i,j\) is \(x-\tilde h_{ij}y\). Its residual squared integral is \(\tilde h_{ij}^2/3-\tilde h_{ij}^3/6\). Summing the directed integrals gives \(F/3\). As the positive part is 1-Lipschitz, comparison to the actual scores \(a_i x+g_{ij}y+b_i\) in the direct sum of \(m(m-1)\) copies of \(L^2([0,1]^2)\) yields
\[
Z\le\sqrt T+\sqrt{(m-1)\sum_i Q_i}
    +\frac{\|(g_{ij}+\tilde h_{ij})_{i\ne j}\|_2}{\sqrt3}.
\tag{3}
\]
The coefficient of \(\sqrt{mD}\) in the middle term is at most \(11/10\). For the entry discrepancy, positive edges contribute at most \((37/10)\sqrt{mD}\). On negative edges, the scaling error in undoing the column normalization has norm at most \((37/10)\sqrt{mD}\). Indeed \(|\sqrt{a_i a_j}-1|\le(51/100)(|a_i-1|+|a_j-1|)\), and the squared sum of the parenthesized expressions over directed pairs is at most \(4(m-1)\sum_i(a_i-1)^2\). The additional \(\rho\) discrepancy has norm at most \((127/125)(19/5)\sqrt{mD}\sqrt{2F}\). Thus (3) gives
\[
Z\le\sqrt T+(11/2)\sqrt{mD}(1+Z).
\]
Using \(\sqrt{mD}<1/420\) and \(\sqrt T<3/5\) first gives \(Z<5/8\). Hence the discrepancy is at most \(9\sqrt{mD}\). Combining (1) and (3) by Cauchy–Schwarz now gives
\[
Z\le 9\sqrt{mD}+\sqrt{\frac1{3S^{m-2}}-\frac{S}{q}D}
\le\sqrt{\frac{1+81 m q/S}{3S^{m-2}}},
\qquad F-1\le 83 m q .
\tag{4}
\]
For the last inequality use \(S^{m-2}\ge1-(m-2)q\).

Let \(t=\max_{i<j}\tilde h_{ij}\). With a nonnegative unit Perron vector \(z\), Cauchy–Schwarz and the secant inequality \(1/(2-h)\le1/2+h/[2(2-t)]\) give
\[
1\le F\left(4\sum_{i<j}\frac{z_i^2z_j^2}{2-\tilde h_{ij}}\right)
\le F\left(1-\frac{1-t}{m(2-t)}\right).
\]
For the second inequality use \( (z^{\circ2})^\top\widetilde H z^{\circ2}\le\sum_i z_i^4\) and \(\sum_i z_i^4\ge1/m\). With \(\epsilon=83mq\), this yields
\[
1-t\le\frac{m\epsilon}{1-m\epsilon}<\frac{21}{5000}.
\]
Relabel the maximizing edge as \(12\). The remaining sum of squares of negative entries of \(\widetilde H\) is at most \(\epsilon+(1-t)+(1-t)^2\). Indeed \(F\ge t^2(2-t)+\sum_{\{i,j\}\ne\{1,2\}}\tilde h_{ij}^2\). Put \(\widehat g_{ij}=g_{ij}/\sqrt{a_i a_j}\). The total squared normalized weak entries have the bound
\[
\sum_{\substack{i<j\\\{i,j\}\ne\{1,2\}}}\widehat g_{ij}^2
\le (1+1/110)^2\left(\epsilon+(1-t)+(1-t)^2\right)
   +\frac{(19/5)^2mD}{2}
<\frac3{500}.
\tag{5}
\]
The last term accounts for \(P\), counting each undirected edge once. Undoing the normalization yields \(|g_{ij}|<2/25\) on every weak edge and \(g_{12}<-97/100\).

## Restoring the orthogonal blocks

Form a competitor with the same \(a_i\), set all weak entries to zero, and replace \(g_{12}\) by \(-\sqrt{a_1a_2}\). This Gram has rank \(m-1\) and is feasible. Shift each bias by the mean of its removed weak interference. Write \(U=\sum_{i<j,\ \{i,j\}\ne\{1,2\}}g_{ij}^2\), and \(v=q/3-q^2/4\). We show that any \(U>0\) strictly improves.

For row \(i\), its core consists of its own input and, for rows \(1,2\), the designated partner. At intercept \(z\) the active own-input risk has second derivative \(0\) for \(z<-a_i\), \(2[1+z(a_i+1)/a_i^2]\) for \(-a_i<z<0\), and \(2\) for \(z>0\). The first derivative is continuous. The curvature is everywhere at least \(-3\), and on \(|z|\le9/100\) at least \(2(1-(9/100)(21/10))\) by (2). The target-inactive contributions are convex. Averaging over the own input and the possible partner gives core curvature at least \(-3q\) globally and \((8/5)q\) on the smaller interval, since the partner is inactive with probability \(S\).

Remove the weak inputs of each row in sequence, replacing each by its mean. At one step condition on the other weak inputs that have not yet been replaced. With probability at least \(1-mq\), all of those inputs are zero. Then the core intercept range upon varying the current input has absolute value at most \(1/125+(2/25)(1+mq/2)<9/100\), including all previous mean shifts. On this event the \((8/5)q\) curvature gives a Jensen saving of \((4/5)qv g_{ij}^2\). On the complement the lower curvature bound gives a possible loss increase at most \((3/2)qv g_{ij}^2\). Thus each removal saves at least \((79/100)qv g_{ij}^2\). Each weak edge is counted in both its rows, giving total savings at least \((79/50)qv U\).

At the resulting pair biases \(|z_i|\le81/10000\). Along the strong-entry replacement write its value as \(-k\), where \(97/100\le k\le127/125\). On a joint active event the derivative of each pair row loss with respect to the entry is
\[
2\int_{[0,1]^2}y((a-1)x-ky+z)\mathbf1_{\{ax-ky+z>0\}}\,dx\,dy.
\]
At \(a=1,z=0\) this derivative is \(-2k/3+k^2/2\) for \(k\le1\), and \(-1/(6k^2)\) for \(k\ge1\). The changing integrand contributes an error bounded by \(|a-1|/2+|z|\). The changing gate region contributes at most
\[
\frac{2k}{a}\left(\frac{|a-1|k}{4}+\frac{|z|}{3}\right),
\]
by bounding the change of the cutoff in \(x\) by \((|a-1|ky+|z|)/a\). Using (2) and the ranges of \(z,k\), the derivative is above \(-21/100\). When the target is inactive the replacement only decreases the prediction, and when the partner is inactive nothing changes. Thus the pair loss can increase by at most \((42/100)q^2(g_{12}+\sqrt{a_1a_2})\).

Let \(B\) be the Gram of the normalized singleton columns. By (5), \(\lambda_{\min}(B)\ge1-\|B-I\|_F>89/100\). The singletons therefore span an \((m-2)\)-dimensional space. For \(i=1,2\), the projection \(p_i\) of the normalized pair column onto that space has squared norm
\[
r_i=\|p_i\|^2\le\frac{\sum_{j\ge3}\widehat g_{ij}^2}{\lambda_{\min}(B)}<\frac7{1000}.
\]
Their components on the one-dimensional perpendicular space have opposite signs, since with the same sign the inner product would be positive. Hence
\[
\frac{g_{12}+\sqrt{a_1a_2}}{\sqrt{a_1a_2}}
=\frac12\left(\|p_1+p_2\|^2+
                 (\sqrt{1-r_1}-\sqrt{1-r_2})^2\right)
\le (r_1+r_2)\left(1+\frac{7/1000}{4(1-7/1000)}\right).
\]
The inequality uses the triangle inequality and rationalization. Applying (2) and the lower bound on \(\lambda_{\min}(B)\) shows that the entry increase is at most \((119/100)U\). Its possible loss increase is at most \((2499/5000)q^2 U\), strictly below \((79/50)qv U\) over the stated \(q\) range.

An optimizer must therefore have \(U=0\). The rank bound and \(g_{12}<0\) then force exact antipodality. The isolated singletons attain zero risk at unit squared length and zero bias, so those are their minimizing parameters. The remaining rows achieve precisely the [one-axis problem](../MAIS-O49/PROOF.md#3-general-mn-and-a-precise-rank-one-reduction). Since all unconstrained optima have coherence one, [compact attainment under each cap](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain) rules out equality with the unconstrained loss for any \(c<1\).

## Extension to the larger activation interval

The same orthogonal-block characterization holds for every \(m=n+1\ge3\) and \(0<q\le1/(2000m^2)\). The antipodal pair is balanced by the [isolated two-feature comparison](EXPLICIT-THREE-FEATURE-CRITICAL-CAP.md#6-extension-through-activation-0005). Thus the unrestricted loss is the [balanced-pair scalar formula](../MAIS-O49/BALANCED-PAIR.md#1-exact-optimization-of-the-balanced-pair). In this range every smaller cap has a quantitative gap,
\[
P_{m,m-1,1-q}(c)-P_{m,m-1,1-q}(1)
\ge\min\{(69/1000)q^2(1-c),q^3/96\},\qquad 0\le c\le1.
\]

### A quadratic bound on the negative spectral shortage

For the Gram decomposition \(I-H+P\) above, assume \(0<\rho=\lambda_{\max}(H)\le1\) and \(F<2\), with \(F\) computed from \(\tilde H=H/\rho\). Let a nonzero kernel vector have positive and negative parts with norms \(u,v\). If one part vanishes, its Rayleigh quotient in \(I-H+P\) implies \(\rho=1\). Otherwise, denote the two induced negative submatrix spectral radii by \(\rho_+,\rho_-\). The kernel equation and the entrywise nonnegativity of both \(H,P\) give
\[
(1-\rho_+)u^2+(1-\rho_-)v^2\le 2\|P\|_{\rm op}uv .
\]
Each induced submatrix contributes at least \((\rho_\pm/\rho)^2\) to \(F\). To see this, normalize it by its own spectral radius and apply \(F\ge1\), using the Perron Cauchy–Schwarz proof above. On scaling back by \(s=\rho_\pm/\rho\le1\), \(f(sh)\ge s^2 f(h)\) for \(f(h)=h^2(2-h)\). A zero induced radius contributes zero. Therefore \(\min(\rho_+,\rho_-)\le\rho\sqrt{F/2}\). The quadratic inequality forces
\[
(1-\rho)(1-\rho\sqrt{F/2})\le\|P\|_{\rm op}^2 .
\]
This follows by comparing the square of the right side of the inequality with \(4(1-\rho_+)(1-\rho_-)u^2v^2\). The two-block quadratic inequality is [checked in Lean](../Formal/MAISO4RowEfficiency.lean). In particular \(F<1.28\) implies \((1-\rho)_+\le 5\|P\|_{\rm op}^2\), which also holds when \(\rho>1\).

### Sharper localization

On the same loss sublevel \(L\le q^2/3\), the [exact singleton profile](EXPLICIT-THREE-FEATURE-CRITICAL-CAP.md#exact-singleton-localization) gives \(.984\le a_i\le1.016\), \(|b_i|<.0088\), using \(q\le1/18000\) and \(mq\le1/6000\). These bounds again give \(U_i\ge.97Q_i\), \(\|G_+\|_F\le3.7\sqrt{mD}\), and \(\|P\|_F\le3.8\sqrt{mD}\). With \(\sqrt{mD}<.00746\), the initial comparison (3) gives \(Z<.65\). For its raw error bound \(5.5\sqrt{mD}(1+Z)\), the term involving \(|\rho-1|\) includes the scale \(a_{\max}\le1.016\) when undoing column normalization. The bound \(Z<.65\) gives \(F<1.28\), so the quadratic shortage estimate applies.

Now use the one-sided doubleton comparison of the three-feature proof. For a negative edge, the perturbation needed to bound the ideal residual above by the actual one is at most \(\tilde h_{ij}(1-\rho\sqrt{a_i a_j})_+y\) in addition to the own slope and bias errors. For a nonnegative edge the ideal residual is zero. Consequently,
\[
Z\le\sqrt T+\left(1.1+\frac{3.7}{\sqrt3}
+1.016\cdot5\cdot(3.8)^2\sqrt2\,Z\sqrt{mD}\right)\sqrt{mD}
<\sqrt T+3.75\sqrt{mD}.
\]
The budget (1) and Cauchy–Schwarz give \(F-1\le15.1mq\). The largest-edge argument after (4) gives \(1-t\le15.1m^2q/(1-15.1m^2q)\). The weak normalized squared sum in (5) is then below \(.0113\), with \(\rho\le1+\|P\|_F\). Thus \(|g_{ij}|<.11\) on all weak edges. The quadratic shortage gives \(g_{12}<-.97\).

### Strict restoration and the capped gap

Remove the weak edges as above. For each single directed removal, condition on every other as-yet-unreplaced interfering input, including the designated strong partner if present. They are all inactive with probability at least \(1-mq\). Including the replaced means and the current mean in the centered intercept gives \(|z|<.0089\). The [third-moment comparison](EXPLICIT-THREE-FEATURE-CRITICAL-CAP.md#averaged-curvature-and-restoration-of-antipodality) bounds \(\mathbb E|X-\mu|^3/v<.751\). On the all-inactive partner event the Jensen saving is at least \([1-2.1(.0089+.11\cdot.751/3)]qv g_{ij}^2\). The complement has possible cost at most \((3/2)qv g_{ij}^2\) by the global curvature lower bound. Thus the sum saves at least \(1.84qvU\).

The strong-entry derivative remains above \(-.21\) on the pair-replacement segment by the perturbation estimate above with \(|z_i|<.0089\). The normalized singleton Gram has minimum eigenvalue above \(.84\), and the squared projections of the strong pair are below \(.014\). Converting their squared projections back into squared Gram entries costs at most \(\sqrt{1.016/.984}/(.984\cdot.84)\). Including the square-root difference term gives \(g_{12}+\sqrt{a_1a_2}\le1.25U\). The two-row loss cost is at most \(2(.21)(1.25)q^2 U\). This is strictly smaller than the savings for \(U>0\).

On the sublevel, a cap \(c\) gives \(g_{12}+\sqrt{a_1a_2}\ge.984(1-c)\). Inserting this into the net restoration saving proves the term \((69/1000)q^2(1-c)\). Outside the sublevel, scaling the zero-bias antipodal pair lowers \(q^2/3\) by at least \(q^3/96\), as in the three-feature comparison. This trial has \(m-2\) exact orthogonal singletons, so its loss bound applies in every dimension here.

Replay the rational comparisons from the repository root.

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_one_excess_sparse_cap.py
~~~
