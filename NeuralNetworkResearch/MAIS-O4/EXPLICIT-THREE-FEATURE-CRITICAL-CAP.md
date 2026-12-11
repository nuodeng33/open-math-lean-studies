# Explicit unit critical cap for three planar features

Let \(q=1-S\), \(0<q\le 1/10000\). In the tied ReLU problem with three features and two hidden dimensions, every unconstrained optimizer is an antipodal pair and one orthogonal unit singleton. Consequently
\[
c^*(3,2,1-q)=1,\qquad P_{3,2,1-q}(1)=F_2(1-q),
\]
where \(F_2\) is the unrestricted one-axis two-feature value. This gives an explicit three-feature interval for the [general sparse block theorem](HIGH-SPARSITY-CRITICAL-CAP.md). Its simpler common bound for \(m=n+1\) gives \(q\le10^{-29}3^{-14}\) here. The new bound uses a joint estimate of the singleton and doubleton events, so the angular localization error is proportional to \(q\).

Write \(a_i=G_{ii}\), \(g_{ij}=G_{ij}\), and \(b_i\) for the Gram entries and biases of a candidate. Let \(v=q/3-q^2/4\) and \(\mu=q/2\) be the input variance and mean. A unit antipodal pair with a perpendicular unit singleton at zero biases has loss \(q^2/3\) by the [pair calculation](HIGH-SPARSITY-CRITICAL-CAP.md#1-localization-at-unit-antipodal-blocks). It suffices to work with candidates of loss at most this value. Minima exist by [compact attainment](ATTAINMENT-AND-PLANAR-JUMPS.md#1-a-common-compact-search-domain).

## 1. Localization using the singleton budget

Let \(U_i=\int_0^1[x-(a_ix+b_i)_+]^2\,dx\) and \(C_{ij}=\int_0^1(g_{ij}x+b_i)_+^2\,dx\) for \(i\ne j\). Put \(D=\sum_i U_i+\sum_{i\ne j} C_{ij}\), so the full singleton contribution is \(qS^2 D\) and \(D\le q/(3S^2)\).

Set \(\delta=(5/3)\sqrt q\le1/60\). For each \(U_i\) there are points in \([1/8,1/4]\) and \([3/4,7/8]\) with prediction residual of magnitude at most \(\sqrt{8U_i}\le\delta\). The predictions at the two points are positive. Their separation is at least \(1/2\), yielding
\[
|a_i-1|\le4\delta\le1/15,\qquad |b_i|\le2\delta\le1/30 .
\]
Let \(Q_i=(a_i-1)^2/3+(a_i-1)b_i+b_i^2\). Since the only possible clipping of the own-input affine score is at its lower endpoint, integration gives
\[
U_i=Q_i+\frac{a_i+1}{3a_i^2}\min(b_i,0)^3 .
\]
The coefficient of the cubic is at most \(3/4\) on \(14/15\le a_i\le16/15\). The inequality \(Q_i\ge b_i^2/4\) gives \(U_i\ge(9/10)Q_i\). Also \(Q_i\ge(a_i-1)^2/12\).

Normalize the positive and negative off-diagonal parts of \(G\) by the column norms, writing the unit-diagonal Gram as \(I-H+P\) with \(H,P\) entrywise nonnegative and zero on the diagonal. Let \(\rho=\lambda_{\max}(H)\). A unit null vector of \(I-H+P\) gives \(\rho\ge1-\|P\|_{\mathrm{op}}\), and positive semidefiniteness gives \(\rho\le1+\|P\|_{\mathrm{op}}\). The positive part \(G_+\) of the off-diagonal Gram entries obeys
\[
\|G_+\|_F^2\le
3\sum_{i\ne j}(\sqrt{C_{ij}}+|b_i|)^2 .
\tag{1}
\]
Indeed \(g_{ij,+}x\le(b_i+g_{ij}x)_+ + |b_i|\) for \(0\le x\le 1\) when \(g_{ij}>0\), and the corresponding norm estimate is trivial when \(g_{ij}\le0\). If \(|b_i|\le B\sqrt{U_i}\), Cauchy–Schwarz gives the bound \(3(1+2B^2)D\) on the right. In the initial box one may use \(B=17/8\), yielding \(\|G_+\|_F\le(11/2)\sqrt D\). A trace-zero symmetric \(3\times3\) matrix has operator norm at most \(\sqrt{2/3}\) times its Frobenius norm. Apply this to \(P\), whose Frobenius norm is at most \((15/14)\|G_+\|_F\). This gives \(\|P\|_{\mathrm{op}}\le(29/6)\sqrt D<1\).

Define \(\tilde H=H/\rho\) and \(F=\sum_{i<j}\tilde h_{ij}^2(2-\tilde h_{ij})\). The two-by-two Rayleigh bound gives \(0\le\tilde h_{ij}\le1\). Also \(\|\tilde H\|_F\le\sqrt 2\): its largest eigenvalue is one, the other two sum to minus one and lie in \([-1,1]\) by symmetry and nonnegativity, so their squares sum to at most one. For \(t=\max_{i<j}\tilde h_{ij}\), take a nonnegative unit Perron vector \(z\). Then
\[
1\le F\left(4\sum_{i<j}\frac{z_i^2z_j^2}{2-\tilde h_{ij}}\right)
\le F\left(1-\frac{1-t}{3(2-t)}\right).
\tag{2}
\]
The first inequality is Cauchy–Schwarz applied to \(z^\top\tilde H z=1\). For the second use the secant bound \(1/(2-h)\le 1/2+h/[2(2-t)]\) for \(0\le h\le t\), apply the spectral bound \((z^{\circ 2})^\top\tilde H z^{\circ 2}\le\sum_i z_i^4\), and use \(\sum_i z_i^4\ge1/3\).

Let \(T\) be the sum of the two active-row conditional losses over the three two-active supports. On each such support compare the directed row's actual preactivation \(a_i x+g_{ij}y+b_i\) with \(x-\tilde h_{ij}y\). The ideal total directed squared loss is \(F/3\) by integration of \(\min(x,\tilde h_{ij}y)^2\). The positive part is 1-Lipschitz, so the triangle inequality in the direct sum of the six \(L^2([0,1]^2)\) spaces gives
\[
\sqrt{F/3}\le \sqrt T + \sqrt{2\sum_i Q_i}
  +\frac{1}{\sqrt 3}\big\|(g_{ij}+\tilde h_{ij})_{i\ne j}\big\|_2 .
\tag{3}
\]

Here are bounds for the two discrepancy terms in (3).

- In the initial box, \(\|(a_i-1)_i\|_2\le(11/3)\sqrt D\), and the geometric-mean derivative bound is \(|\sqrt{a_i a_j}-1|\le(15/28)(|a_i-1|+|a_j-1|)\). The six-entry scaling error has norm at most \((28/5)\sqrt D\), since \(\sum_{i\ne j}(|a_i-1|+|a_j-1|)^2\le8\sum_i(a_i-1)^2\). On negative edges the remaining discrepancy after scaling is bounded by \(|\rho-1|\|\tilde H\|_F\). Thus the discrepancy on negative edges has norm less than \((63/5)\sqrt D\). Its support is disjoint from the positive discrepancy \(G_+\), of norm at most \((11/2)\sqrt D\). Their combined norm is less than \(14\sqrt D\). Since \(2\sum Q_i\le(20/9)D\), the two discrepancy terms in (3) together are at most \(10\sqrt D\).
- In the smaller box \(|a_i-1|\le1/200,\ |b_i|\le3/1000\), the same cubic comparison gives \(U_i\ge(99/100)Q_i\). Now \(\|(a_i-1)_i\|_2\le(7/2)\sqrt D\), \(|b_i|\le(101/50)\sqrt{U_i}\), \(\|G_+\|_F\le(21/4)\sqrt D\), and \(\|P\|_{\mathrm{op}}\le(13/3)\sqrt D\), by (1) and normalization. The geometric-mean derivative bound \(51/100\) gives a six-entry scaling error of norm at most \((51/10)\sqrt D\). Including the \(\rho\) discrepancy gives negative-edge norm less than \((23/2)\sqrt D\). Together with the positive edges this is less than \((51/4)\sqrt D\). The two discrepancy terms in (3) together are at most \(9\sqrt D\), using \(\sqrt3>17/10\) and \(\sqrt{200/99}<3/2\).

The retained two-support-type lower bound on the full loss gives \(qS^2D+q^2ST\le q^2/3\). If \(M\sqrt D\) bounds the discrepancy in (3), it follows that
\[
\sqrt{F/3}\le M\sqrt D+\sqrt{\frac{1}{3S}-\frac{S}{q}D}
\le \sqrt{\frac{1}{3S}\left(1+\frac{M^2q}{S}\right)} .
\tag{4}
\]
The second inequality is Cauchy–Schwarz. First use \(M=10\). By \(F\ge1\) from (2), and concavity of the square root in the first inequality of (4), \(d=\sqrt D\) satisfies
\[
d^2\le \frac{2q}{\sqrt3\,S^{3/2}}\left(10d+\frac{1/\sqrt S-1}{\sqrt3}\right)
\le 12qd+q^2 .
\]
Here \(1/\sqrt S\le 1+q\). This gives \(d<13q\). Consequently \(|a_i-1|\le(11/3)d<1/200\) and \(|b_i|\le (17/8)d<3/1000\), so the second discrepancy estimate applies. Use \(M=9\) in (4) to get \(F-1\le1/120\).

Relabel the largest entry of \(\tilde H\) as \(\tilde h_{12}=t\). By (2),
\[
1-t\le1/39,\qquad
\tilde h_{13}^2+\tilde h_{23}^2
\le (F-1)+(1-t)+(1-t)^2
\le \frac1{120}+\frac1{39}+\frac1{39^2}.
\]
Also \(|\rho-1|\le (13/3)d\le169/30000\). Undoing the diagonal normalization gives
\[
g_{12}<-24/25,\qquad
|g_{13}|,|g_{23}|<19/100.
\tag{5}
\]
For negative weak edges use the preceding sum-of-squares bound and the scale factor \((201/200)(1+169/30000)\). Positive weak edges are bounded by \((21/4)d\) from (1). For the strong edge use the lower scale factor \((199/200)(1-169/30000)\) and \(t\ge38/39\).

## 2. Strict improvement to orthogonal blocks

Keep the three diagonal entries. Replace \(g_{12}\) by \(-\sqrt{a_1a_2}\), set \(g_{13},g_{23}\) to zero, and shift each bias by the mean of its removed interference. Write \(U=g_{13}^2+g_{23}^2\). We show that the improvement from interference removal is strictly greater than the possible cost of restoring antipodality whenever \(U>0\).

For each core row let its inputs include only its own coordinate and, on rows 1 and 2, the designated partner. For \(a\in[199/200,201/200]\) define \(\phi_a(z)=\int_0^1[x-(ax+z)_+]^2\,dx\). Its continuous first derivative has almost-everywhere second derivative
\[
\phi_a''(z)=
\begin{cases}
0&z<-a,\\
2[1+z(a+1)/a^2]&-a<z<0,\\
2&z>0.
\end{cases}
\]
Thus it is bounded below by \(-3\) everywhere. On \(|z|\le39/200\) it is bounded below by \(2(1-(39/200)(203/100))>1.208\). For a pair core row, the target-inactive contribution is convex in its intercept. In the target-active contribution, with probability \(S\) the partner is inactive and the stronger curvature bound applies; with probability \(q\) the universal lower bound applies. Therefore each pair core row has curvature at least \((6/5)q\) on \(|z|\le39/200\). Centering its removed input gives a Jensen saving of at least \((3/5)qv g_{i3}^2\) on row \(i\), since the actual preactivation intercept ranges between \(b_i\) and \(b_i+g_{i3}\), within this interval by (5).

For the singleton core, the curvature lower bounds on the same small interval and globally are \((6/5)q\) and \(-3q\), respectively. Remove its two weak inputs sequentially as centered independent nuisances. For the first removal, condition on the other input. When it is inactive the full intercept interval is again within \(|z|\le39/200\), giving a Jensen saving of at least \((3/5)qv\) times the removed squared entry. When it is active, the universal bound instead gives a possible increase of at most \((3/2)qv\) times that entry. After averaging, the saving is at least \((59/100)qv\) times the removed squared entry. In the second removal the other input is already replaced by its mean, shifting the intercept by at most \(\mu(19/100)\). The full interval remains inside \(|z|\le39/200\), giving the stronger \((3/5)qv\) saving. Summed over the three rows, interference removal saves at least \((119/100)qv U\).

At the resulting pair biases \(z_i=b_i+\mu g_{i3}\) we have \(|z_i|\le31/10000\). Only the joint active event can increase the loss on replacing \(g_{12}\) by the antipodal entry; on a target-inactive event the larger negative entry cannot increase the output. Along the replacement segment write its entry as \(-k\), with \(24/25\le k\le201/200\). The conditional active derivative with respect to the entry is
\[
2\int_{[0,1]^2} y\,((a-1)x-ky+z)\,
                      \mathbf 1_{\{ax-ky+z>0\}}\,dx\,dy .
\]
At \(a=1,z=0\) this is \(-2k/3+k^2/2\) for \(k\le1\), and \(-1/(6k^2)\) for \(k\ge1\). It is at least \(-112/625\) on the segment. Changing \(a,z\) adds an error in magnitude of at most
\[
\frac{|a-1|}{2}+|z|
+\frac{2k}{a}\left(\frac{|a-1|k}{4}+\frac{|z|}{3}\right)
<\frac{19}{100}-\frac{112}{625}.
\]
The first two terms bound the direct integrand change. The last term bounds the moving gate interval, whose length for each \(y\) changes by at most \((|a-1|ky+|z|)/a\). Thus the derivative remains above \(-19/100\), so the two-row pair cost is at most \((19/50)q^2(g_{12}+\sqrt{a_1a_2})\).

To bound the entry change, project the two unit pair directions onto the singleton axis. Let their signed components be \(p_1,p_2\), with squared magnitudes \(r_i=p_i^2\le1/25\) by (5). The perpendicular components are opposite in sign, since otherwise their full inner product could not be negative at the observed magnitude. Therefore
\[
\frac{g_{12}+\sqrt{a_1a_2}}{\sqrt{a_1a_2}}
=\frac12\left[(p_1+p_2)^2+
  \big(\sqrt{1-r_1}-\sqrt{1-r_2}\big)^2\right]
\le\frac{97}{96}(r_1+r_2).
\]
This uses \((p_1+p_2)^2\le2(r_1+r_2)\) and rationalizing the square-root difference. As \(r_i=g_{i3}^2/(a_i a_3)\), the entry change is at most \((103/100)U\). The pair cost is thus at most \((1957/5000)q^2 U\), strictly below \((119/100)qv U\) for \(U>0\) and \(q\le1/10000\).

Every optimizer has \(U=0\), and the planar rank bound and \(g_{12}<0\) force exact antipodality. The isolated singleton in an optimizer must have squared length one and bias zero because it can reconstruct exactly. The remaining two rows have the isolated one-axis optimum, giving the stated value. Every unconstrained optimizer has coherence one, so attainment under each cap excludes equality to its loss at any \(c<1\).
