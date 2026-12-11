# Explicit unit critical cap for three planar features

[Section 6](#6-extension-through-activation-0005) proves the result through \(0<q\le1/200\), including the exact unrestricted loss and a quantitative gap at every smaller cap.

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

## 3. Extension through activation 0.001

The same exact conclusion holds for \(0<q\le1/1000\). Two estimates enlarge the range. In the doubleton comparison only a shortfall in the magnitude of a negative entry matters. In the interference removal, the curvature loss is averaged against the centered input through a third-moment bound.

Retain the definitions of \(D,T,Q_i,H,P,\rho\) from Section 1, and put \(d=\sqrt D\). The initial singleton bounds give \(d\le19/1000\), \(39/50\le a_i\le61/50\), and \(|b_i|\le106/1000\). To obtain the length and bias bounds, use the same two sample intervals with \(\delta\le53/1000\). On this box \((a_i+1)/(3a_i^2)<1\), so \(U_i\ge(9/16)Q_i\). Consequently
\[
\|(a_i-1)_i\|_2\le\tfrac{14}3 d,\qquad |b_i|\le\tfrac83\sqrt{U_i},\qquad
\|P\|_F^2\le76D.
\]
The last inequality uses (1) and the minimum squared length \(39/50\).

### One-sided doubleton localization

If \(P=0\), the planar rank condition gives \(\rho=1\). Otherwise \(H\) has at most two edges. Its Perron eigenvalue squared is the sum of the squared negative normalized entries. The unit-diagonal Gram determinant equation with normalized off entries \(g_1,g_2,g_3\) is \(1=\sum g_i^2-2g_1g_2g_3\). With one negative entry, the product term can add at most the sum of the squared positive entries, since the negative magnitude is at most one and \(2xy\le x^2+y^2\). With two negative entries the product term is nonpositive. With no negative entry the same equation would require the sum of the squared positive entries to be at least one, contrary to \(\|P\|_F^2\le76D\). Thus in all cases
\[
 1-\rho^2\le\|P\|_F^2,\qquad \rho>49/50,\qquad
 (1-\rho)_+\le39D.
\]

For a negative entry the absolute ideal residual at normalized interference \(h=\tilde h_{ij}\) is \(\min(x,hy)\). Comparing first to the same ideal row with interference \(|g_{ij}|\) gives an error at most \((h-|g_{ij}|)_+y\). Comparing that intermediate row to the actual row gives the additional pointwise error \(|(a_i-1)x+b_i|\). For a nonnegative entry the ideal residual is zero. Therefore (3) holds with its final norm replaced by
\[
\big\|\tilde h_{ij}(1-\rho\sqrt{a_i a_j})_+\big\|_2 .
\]
Here the norm runs over directed pairs. If \(C\) bounds both derivatives of the geometric mean on the squared-length box and \(A_{\max}\) is its upper endpoint, this norm is at most
\[
2C\|(a_i-1)_i\|_2+\sqrt2\,A_{\max}(1-\rho)_+ .
\]
Indeed, the positive shortfall is bounded by \(C(|a_i-1|+|a_j-1|)+A_{\max}(1-\rho)_+\). Each row of \(\tilde H\) has squared norm at most one and its total squared norm is at most two.

Using \(C=2/3\), the two discrepancy terms are at most \((13/2)d\). The singleton-doubleton budget still gives (4). Since \(F\ge1\), concavity of the square root in its first bound gives
\[
d^2\le\frac{2q}{\sqrt3 S^{3/2}}
  \left(Md+\frac{1/\sqrt S-1}{\sqrt3}\right)
 \le \tfrac65 Mqd+\tfrac7{10}q^2 .
\]
Here \(1/\sqrt S\le1+q\), and the other two constants use \(q\le1/1000\). With \(M=13/2\) the inequality implies \(d<8q\).

This estimate improves the box to \(24/25\le a_i\le26/25\) and \(|b_i|\le22/1000\). Recomputing the same bounds gives \(U_i\ge(93/100)Q_i\), \(\|(a_i-1)_i\|_2\le(18/5)d\), and \(|b_i|\le(52/25)\sqrt{U_i}\). Now (1) gives \(\|P\|_F^2\le(63/2)D\), so \(\rho>99/100\) and \((1-\rho)_+\le16D\). With \(C=21/40\), the new discrepancy constant is \(M=19/5\). The same quadratic inequality for \(d\) implies \(d<(19/4)q\). It follows that
\[
a_i\in[491/500,509/500],\qquad |b_i|<1/100,\qquad F-1<31/2000 .
\]

Let \(\tilde h_{12}=t\) be a largest entry. For fixed \(t\), the exact pair-energy comparison for the unit-diagonal rank-two negative Gram \(I-\tilde H\) minimizes \(F\) at two equal other entries. Its minimum for \(1/2\le t\le49/50\) is the smaller of the equilateral value \(9/8\) and the value \(1.017608\) at \(t=49/50\). Both exceed \(1+31/2000\). Hence \(t>49/50\), and
\[
\tilde h_{13}^2+\tilde h_{23}^2
\le F-t^2(2-t)
<31/2000+1/50+1/2500<(19/100)^2.
\]
Using \(\rho\le1+\|P\|_{\mathrm{op}}\le1+6d\) for the weak negative entries and (1) for the positive ones proves
\[
g_{12}<-24/25,\qquad |g_{13}|,|g_{23}|<1/5 .
\]
[Exact pair-energy comparison](THREE-FEATURE-HIGH-SPARSITY.md#2-exact-optimization-of-the-pair-coefficient)

### Averaged curvature and restoration of antipodality

Keep the squared lengths and remove the two weak edges as in Section 2. For a core row with no other active interfering input, when a weak input \(X\) is replaced by its mean the random intercept is \(z+g(X-\mu)\), with \(|z|\le51/5000\) and \(|g|<1/5\). The same bound on \(z\) includes the mean shift from a weak input already removed. These intercepts lie above \(-a\), so their own-active risk is the affine squared error minus \((a+1)(-z)_+^3/(3a^2)\). For \(r(z)=(-z)_+^3\), the second derivative \(6(-z)_+\) is \(6\)-Lipschitz. Taylor's formula with integrated remainder gives
\[
\mathbb E[r(z+g(X-\mu))]-r(z)
\le 3(-z)_+g^2v+|g|^3\mathbb E|X-\mu|^3.
\]
The centered third absolute moment is at most \(q/4+q^3/8\): the uniform component contributes \(q((1-\mu)^4+\mu^4)/4\), and the atom contributes \(S\mu^3\). Thus \(\mathbb E|X-\mu|^3/v<19/25\). Since \((a+1)/a^2<103/50\), the conditional own-active Jensen saving is at least \((87/100)vg^2\).

On a support where another interfering input is active, the global lower curvature \(-3\) of the own-active risk bounds the possible Jensen increase by \((3/2)vg^2\). The own-inactive part is convex on every support. Since the other input is inactive with probability \(S\), each directed removal saves at least \((43/50)qvg^2\), using \(q\le1/1000\). Thus the total saving is at least \((43/25)qvU\) for \(U=g_{13}^2+g_{23}^2\).

For the antipodal restoration use the conditional derivative bound of Section 2 with \(a\in[491/500,509/500]\), \(24/25\le k\le509/500\) and \(|z_i|\le101/10000\). Its perturbation estimate gives a derivative above \(-11/50\) on each active pair row. As in Section 2 the squared projections onto the singleton axis are at most \(1/24\). The squared-length bounds and the square-root difference estimate give \(g_{12}+\sqrt{a_1a_2}\le(11/10)U\). The pair risk can therefore increase by at most \((121/250)q^2U\), whereas \((43/25)qvU>(121/250)q^2U\) if \(U>0\). Every optimizer has \(U=0\), and the rank and negative strong entry force antipodality. The singleton is exact and the optimal value is \(F_2(1-q)\). Since every optimum has coherence one, \(c^*(3,2,1-q)=1\).

The same comparison gives an explicit gap for all \(0\le c\le1\),
\[
P_{3,2,1-q}(c)-P_{3,2,1-q}(1)
\ge \min\{(79/1000)q^2(1-c),\ q^3/96\}.
\]
For a feasible model with loss at most \(q^2/3\), the cap gives \(g_{12}+\sqrt{a_1a_2}\ge(491/500)(1-c)\). Together with the above restoration bound, this gives \(U\ge (491/500)(1-c)/(11/10)\). Multiply by the net saving \((43/25)qv-(121/250)q^2\). For a model with loss above \(q^2/3\), use a scaled antipodal pair with zero bias. The unit pair has loss \(q^2/3\). If \(X,Y\) are independent inputs, put \(C_0=\mathbb E[X(X-Y)_+]\) and \(H_0=\mathbb E[(X-Y)_+^2]=v\). Then \(C_0-H_0=\mathbb E[Y(X-Y)_+]=q^2/24\), by integrating the two-active event. Optimizing the common squared length improves the unit pair loss by \(2(C_0-H_0)^2/H_0\ge q^3/96\).

The normalized determinant inequality used in the localization is [verified in Lean](../Formal/MAISO4RowEfficiency.lean).

The rational bounds in this section can be checked with:

~~~text
python -B NeuralNetworkResearch/MAIS-O4/verify_extended_sparse_three_cap.py
~~~

## 4. Exact unrestricted loss on the extended interval

For \(0<q\le1/1000\) the optimal one-axis pair in the preceding result is balanced. Thus the exact value of \(P_{3,2,1-q}(1)\) is the [scalar balanced-pair formula](../MAIS-O49/BALANCED-PAIR.md#1-exact-optimization-of-the-balanced-pair)
\[
\frac{2q}{3}-\frac{2C(\beta_*)^2}{H(\beta_*)},
\qquad 2C'(\beta_*)H(\beta_*)-C(\beta_*)H'(\beta_*)=0,\qquad 0<\beta_*<1 .
\]
Here \(C,H\) are the pair moments given there, and the equation has a unique root in the stated interval.

For the balance proof, consider the isolated two-feature problem. The same initial singleton estimates apply to \(qS D+q^2 T\le q^2/3\). Both squared lengths are at least \(39/50\). If the Gram entry were positive it would be at least \(39/50\) by collinearity. Then on the upper half of the transverse singleton support the spurious output would be at least \((39/50)/2-106/1000\), whose squared integral exceeds the singleton budget. Hence the pair entry is \(-k=-\sqrt{a_1a_2}\).

Compare the active pair to unit antipodes using the one-sided estimate of Section 3. In the two directed rows the coefficient discrepancy contributes at most \(\sqrt{2/3}(1-k)_+\), and the own-coefficient and bias discrepancy is at most \((\sum_i Q_i)^{1/2}\). The initial box therefore gives \(1/\sqrt3\le\sqrt T+5d\). Combining this with \(qS D+q^2T\le q^2/3\) and concavity of the square root yields \(d<6q\). In particular every minimizing pair has
\[
a_i\in[97/100,103/100],\qquad |b_i|\le16/1000.
\]

On this convex box the two own singleton terms have Hessian at least \(I/20\) before multiplication by \(qS\). Indeed the affine quadratic has Hessian at least \(I/8\) as seen from its principal minors. The correction \(c(a)\min(b,0)^3\), with \(c(a)=(a+1)/(3a^2)\), has Hessian norm below \(7/100\) from the bounds \(c\le7/10,\ |c'|\le11/10,\ c''\le3\). The squared positive part on the origin and the other singleton contributions are convex. For the latter, \(-\sqrt{a_1a_2}\,y+b_i\) is convex for every \(y\ge0\), and squared positive part is convex and nondecreasing.

The joint-uniform contribution has Hessian bounded below by \(-20I\) on the same box. To see this, regard the conditional own risk \(\phi_a(z)\) as a function of \((a,z)\). In a chamber with active threshold \(r=-z/a\in(0,1)\), its Hessian is
\[
 2\int_r^1 (x,1)^\top(x,1)\,dx-\frac{2r}{a}(r,1)^\top(r,1) .
\]
It is bounded below by \(-4I/a\), also valid in the entirely active and inactive chambers. The first derivative agrees at the chamber boundaries. For \(z_i=b_i-ky\), \(\|\nabla k\|^2<27/50\) and \(\|\nabla^2 k\|<3/5\), by differentiating the geometric mean. Also \(|\partial_z\phi_a(z_i)|<21/10\), since the positive output is at most \(1.046\) and the target lies in \([0,1]\). Along any unit direction in the four pair parameters, the sum of \(a_i'^2+z_i'^2\) over the two rows is at most \(1+2(1+27/50)\). Applying the chain rule to the two rows therefore bounds their joint second derivative below by
\[
-\frac4{97/100}\bigl(1+2(1+27/50)\bigr)-2(21/10)(3/5)>-20 .
\]
This bound gives weak convexity across the chamber boundaries as well. Along each line segment the first derivative is continuous, with the chamber estimates on the smooth pieces. If a segment lies in a boundary, the same bound follows from the limits from an adjacent chamber. Integration over \(y\in[0,1]\) preserves the bound.

The total loss on the box is now strictly convex because \(qS/20-20q^2>0\). The exchange of the two rows preserves the box and the loss, so the unique pair optimum in squared lengths and biases has equal lengths and equal biases. This proves the evaluation above. The same rational verifier checks the estimates.

## 5. Extension through activation 0.002

For \(0<q\le1/500\) every unrestricted minimizer still consists of a balanced antipodal pair and an exact orthogonal singleton. Its loss is the scalar formula in Section 4. At every cap \(0\le c\le1\),
\[
P_{3,2,1-q}(c)-P_{3,2,1-q}(1)
\ge\min\{(53/1000)q^2(1-c),\ q^3/96\}.
\]
All decimal constants below are rational. The verifier from Section 3 checks the bounds for this larger interval as well.

### Exact singleton localization

For the own-input error \(U_i\), suppress the index and write \(a\) for the squared length. The exact minimum over its bias is
\[
\min_b U=\begin{cases}(1-a)^2/12,&0\le a\le1,\\(a-1)^2/[3(a+1)^2],&a\ge1.\end{cases}
\]
For \(a\le1\) the optimal nonnegative bias is \((1-a)/2\); a negative bias underpredicts by at least \((1-a)x\). For \(a>1\), a negative bias \(-ar\) gives an active interval \((r,1)\). The own-loss derivative in \(r\) has sign \((a+1)r-(a-1)\) for \(r<1\). Substitution of \(r=(a-1)/(a+1)\) gives the stated minimum. Also \(|b|\le2\max(1,a)\sqrt U\). For nonnegative \(b\) this follows by minimizing the affine quadratic over \(a\). For negative \(b=-ar\), \(r<1\), minimize the active integral \(\int_0^{1-r}(r-(a-1)y)^2dy\) over the slope. Adding the inactive integral gives \(U\ge r^2(3+r)/12\). The sublevel \(L\le q^2/3\) excludes \(b\le-a\) for \(a>0\) and excludes \(a=0\).

The integral formula for \(r\in[0,1]\) and the factorization of the own-loss gap from \(r_*=(a-1)/(a+1)\) are [checked in Lean](../Formal/MAISClipping.lean).

For \(d=\sqrt D\) the length and bias bounds start with \(d<.026\). At each stage let \(a_-,a_+\) bound the squared lengths and let \(U_i\ge\gamma Q_i\). The preceding profile and the explicit cubic in the singleton loss give the length box and \(\gamma\). From (1), \(\|P\|_F^2\le pD\) with \(p\ge3(1+8a_+^2)/a_-^2\). The determinant inequality gives \((1-\rho)_+\le\kappa D\), with \(\kappa\ge p/(1+\sqrt{1-pd^2})\). The one-sided comparison (3) now has total discrepancy at most \(Md\), using
\[
M\ \ge\ \sqrt{2/\gamma}+2\sqrt{a_+/(a_-\gamma)}
             +a_+\kappa\sqrt{2/3}\,d .
\]
In the last term, \(d\) can be replaced by its current upper bound. The concavity estimate in Section 3 gives \(d^2\le(29/25)Mqd+(17/50)q^2\), since the exact constant on \(q^2\) is \(2/[3S^2(1+\sqrt S)]\). The three applications use the following bounds.

| \(d\) upper bound | \(a_-\) | \(a_+\) | \(\lvert b_i\rvert\) upper bound | \(\gamma\) | \(p\) | \(\kappa\) | \(M\) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| .026 | .909 | 1.095 | .057 | .824 | 39 | 20 | 4.45 |
| .0105 | .963 | 1.038 | .022 | .937 | 32 | 17 | 3.79 |
| .009 | .968 | 1.032 | .019 | .945 | 31 | 16 | 3.72 |

Equation (4) gives \(F-1<.030\) in the last box. The fixed-largest-entry comparison in Section 3 gives \(t>.963\). For the other two nonnegative entries \(x,y\) of \(\tilde H\), the first estimate is \(x^2+y^2\le F-t^2(2-t)<.262^2\). The determinant of \(I-\tilde H\) gives \(1=t^2+x^2+y^2+2txy\). Therefore, whenever \(x,y\le m\),
\[
F-1\ge A(x^2+y^2)-2Bxy,\quad
A=1-m+\frac{t^2}{1+t},\quad B=t\left(1-\frac{t^2}{1+t}\right).
\]
With \(B\le.53\) and \(t>.963\), completing the square bounds either coordinate squared by \(.030/(A-B^2/A)\). Starting with \(m=.262\) gives \(x,y<.176\); the next application gives \(x,y<.168\). For the actual Gram, \(\rho\le1+\sqrt{2p/3}\,d\) by the trace-zero spectral bound on \(P\), and (1) also bounds the positive entries. The resulting bounds are \(g_{12}<-.93\) and \(|g_{13}|,|g_{23}|<.182\).

### Restoration with the exact conditional derivative

For the change of the strong entry, use the actual derivative of \(\int_0^1\phi_a(z-ky)\,dy\) with respect to the entry \(-k\), where \(.93\le k\le1.032\), \(.968\le a\le1.032\), and \(|z|<.0192\). Set \(C=(a+1)/a^2\). Integrating the derivative on the continued middle chamber gives
\[
D_0=(a-1)/2+z-2k/3+C(z^2/2-2zk/3+k^2/4).
\]
The true derivative equals \(D_0\) with the two tail corrections subtracted. For the positive intercept tail, the correction is at most \(C(z_+)^4/(12k^2)\), from integrating \(Cy(z-ky)^2\). For the tail below \(-a\), put \(J=(k-a-z)_+\). Its correction is at most \(J^2/(ak)+CJ^3/(3k)\), by integrating \(y(2\xi/a+C\xi^2)\) with \(\xi=ky-a-z>0\) and \(y\le1\). To bound \(D_0\) from below, use \(a=.968\) in its first term and \(C=1.90\) in the nonnegative quadratic term. The resulting polynomial increases in \(k\) and decreases in \(z\) on the box, so its minimum is at \((k,z)=(.93,.0192)\). Using \(C<2.101\) in the tail bounds gives a derivative greater than \(-.237\).

Let \(U=g_{13}^2+g_{23}^2\). As in Section 2, the unit pair directions have opposite signs on the perpendicular to the singleton axis. Their squared projections onto that axis are bounded by \(r=(.182/.968)^2\). In the estimate of Section 2, the square-root difference term costs at most an extra factor \(1+r/[4(1-r)]\). The conversion from squared unit projections back to squared Gram entries costs at most \(\sqrt{1.032/.968}/.968\), since the ratio for each term is \(\sqrt{a_j/a_i}/a_3\) with \(\{i,j\}=\{1,2\}\). The product is less than \(27/25\), hence \(g_{12}+\sqrt{a_1a_2}\le(27/25)U\). Restoring the pair costs at most \(2(.237)(27/25)q^2 U\).

For the weak-edge removal in Section 3 use \(|z|\le.0194\), \(|g|\le.182\), \(\mathbb E|X-\mu|^3/v<.752\) and \(C<2.101\). The global lower curvature remains \(-3\) for the active own-input loss. The total saving divided by \(U\) is at least
\[
2qv\,[S(1-2.101(.0194+.182(.752)/3))-3q/2] .
\]
After subtracting the restoration cost, the net saving exceeds \((.053)(27/25)q^2 U/.968\). For a capped model, \(g_{12}+\sqrt{a_1a_2}\ge.968(1-c)\), which proves the first term of the stated gap on the sublevel. Outside the sublevel, the zero-bias trial from Section 3 gives the second term. In the unrestricted problem every optimum must have \(U=0\).

### Balance on the larger interval

For an isolated pair on the same loss sublevel, \(qS D+q^2T\le q^2/3\). The initial singleton bounds above apply. A positive Gram entry by collinearity would have magnitude at least \(.909\), so the spurious output on the upper half of the transverse singleton support would exceed \(.909/2-.057\), contradicting the budget. For the antipodal pair the one-sided discrepancy estimate reduces to
\[
1/\sqrt3\le \sqrt T+M_2 d,\qquad M_2=\frac{1+2\sqrt{a_+/a_-}}{\sqrt\gamma}.
\]
Here the own-coefficient discrepancy uses one directed comparison per row, and the shared Gram entry has magnitude \(\sqrt{a_1a_2}\). The budget and the tangent bound for the square root give \(d\le2M_2q/(\sqrt3 S)\). The initial box gives \(M_2<3.60\) and \(d<.0084\). The singleton estimates then give \(a_i\in[.970,1.030]\), \(|b_i|<.0174\), \(\gamma=.951\), and \(M_2<3.16\). This puts all minimizers in the convexity box of Section 4. Since \(S/20-20q>0\) throughout the larger interval, that proof gives balance and the exact scalar loss.

## 6. Extension through activation 0.005

For \(0<q\le1/200\), every unrestricted minimizer still consists of an orthogonal unit singleton and a balanced antipodal pair, with the loss in Section 4. For \(0\le c\le1\),
\[
P_{3,2,1-q}(c)-P_{3,2,1-q}(1)
\ge \min\{(32/1000)q^2(1-c),q^3/96\}.
\]
The extension uses the exact first variation of the doubleton risk. Its own-slope and tied-entry terms partly cancel.

### Doubleton comparison with the exact linear term

Use the notation and sublevel \(L\le q^2/3\) from Sections 1 and 5. Write \(s_i=a_i-1\), \(d=\sqrt D\), and \(h_{ij}=\tilde h_{ij}\). Let \(d_0\) bound \(d\), let \(a_-,a_+\) bound the squared lengths, and let \(U_i\ge\gamma Q_i\), \(\|P\|_F^2\le pD\), and \((1-\rho)_+\le\kappa D\), as before. When two negative edges and one positive edge occur, let \(e\) be the positive normalized entry. The determinant gives \(\rho^2=1-e^2+2eH_{12}H_{13}\le1-e^2+e\rho^2\) after relabeling. Since \(e<1\), \(\rho^2\le1+e\) and \((\rho-1)_+\le e/2\). A single negative edge gives \(\rho\le1\), and with no positive edge \(\rho=1\). Hence \(|\rho-1|\le R d\), where \(R=\max\{\sqrt{p/8},\kappa d_0\}\).

The determinant bound on \(\rho^2\) is [checked in Lean](../Formal/MAISO4RowEfficiency.lean). For a directed negative edge \(h=h_{ij}>0\), start at slope one, bias zero and entry \(-h\). Differentiating the conditional active loss over \(x>hy\) gives its derivatives in the slope, bias and Gram entry,
\[
-h/2+h^3/4,\qquad -h+2h^2/3,\qquad -2h/3+h^2/2 .
\]
Interpolate linearly to \(a_i,b_i,g_{ij}\) and write \(\eta_{ij}=g_{ij}+h\). Since \(\sqrt{a_i a_j}=1+(s_i+s_j)/2-E_{ij}\), where \(0\le E_{ij}\le(s_i-s_j)^2/(8a_-)\), the sum of the first variations is bounded below by
\[
\sum_i(\ell_i s_i+m_i b_i)-[1.62/(a_-\gamma)+.76a_+\kappa]D,
\quad
m_i=\sum_{j\ne i}(-h_{ij}+2h_{ij}^2/3),\quad
\ell_i-m_i/2=\sum_{j\ne i}h_{ij}^2(1/3-h_{ij}/4).
\]
In fact the first error term bounds \(2\sum_{i<j}f(h_{ij})E_{ij}\), with \(f(h)=h^2(2/3-h/2)\le9/50\), using \(\sum_{i<j}(s_i-s_j)^2\le36D/\gamma\). The second bounds the adverse part of the change in \(\rho\). It uses \(\sum_{i<j}f(h_{ij})<.38\), by setting \(x=\sum_{i<j}h_{ij}^2\le1\), applying \(\sum h_{ij}^3\ge x^{3/2}/\sqrt3\), and maximizing \(2x/3-x^{3/2}/(2\sqrt3)\) on \([0,1]\).

Cauchy–Schwarz gives \(|m_i|\le3/4\) and \(\sum_i|m_i|\le2\), using \(\sum_{i<j}h_{ij}\le3/2\). Also \(h(1/3-h/4)\le1/9\) and \(\|\tilde H\mathbf1\|^2\le3\). The squared dual norm of the linear term relative to \(\sum_i Q_i\) is therefore
\[
\sum_i[12(\ell_i-m_i/2)^2+m_i^2]\le35/18 .
\]

For the Taylor remainder use the conditional Hessian from Section 4. At an interior moving threshold \(r\in[0,1]\), its negative term contributes \((s_i r+b_i+\eta_{ij}y)^2/a_-\) to the bound after integration of the Taylor weight. The other chambers have nonnegative second derivative along the interpolation, and first derivatives match at the clipping boundaries. Since \(|s_i r+b_i|^2\le4Q_i\), the norm of the own perturbations over the directed rows and \(y\in[0,1]\) is at most \(\sqrt{8/\gamma}\,d\). The Gram perturbations satisfy
\[
\|\eta\|_F\le
[\sqrt{a_+/a_-}\sqrt{12/\gamma}+\sqrt2\,a_+ R]d
\]
by the geometric-mean comparison weighted by \(h_{ij}\) and \(\|\tilde H\|_F\le\sqrt2\). Under integration, the factor \(y\) contributes \(1/\sqrt3\). Summing the linear and quadratic bounds gives
\[
T\ge F/3-L_1d-Nd^2,\qquad
L_1\ge\sqrt{35/(18\gamma)},\qquad
N\ge\frac{1.62}{a_-\gamma}+.76 a_+\kappa+
\frac{(\sqrt{8/\gamma}+2\sqrt{a_+/(a_-\gamma)}+\sqrt{2/3}\,a_+R)^2}{a_-}.
\]
The comparison only counts the negative edges, so all remaining directed losses can be discarded. Combining with \(qS^2D+q^2ST\le q^2/3\) and \(F\ge1\) gives
\[
(S-qN)d^2\le qL_1d+q^2/(3S),\qquad
F-1\le q/S+\frac{3qL_1^2}{4(S-qN)} .
\]
The rational verifier checks the successive bounds \(d<.0411,\ .0201,\ .0131,\ .012\). The final box has \(a_i\in[.958,1.043]\), \(|b_i|<.0251\), \(L_1=1.448\), and \(N=63\), giving \(F-1<.0167\).


### Orthogonal restoration and the exact balanced loss

The fixed-largest-entry comparison gives \(t>.98\). Completing the square as in Section 5 bounds the weak normalized negative edges by \(.121\), starting at \(.193\) and using \(.125\) as an intermediate bound. The original entries satisfy \(g_{12}<-.936\) and \(|g_{13}|,|g_{23}|<.133\). The conditional derivative from Section 5 is greater than \(-.244\) for \(.936\le k\le1.043\) and \(|z|<.0255\). In the lower clipping tail use \(k\le\sqrt{a_i a_j}\le(a_i+a_j)/2\), giving \(J\le(1.043-.958)/2+.0255\). The projection estimate gives \(g_{12}+\sqrt{a_1a_2}\le1.095 U\), where \(U=g_{13}^2+g_{23}^2\).

The averaged curvature calculation uses \(C<2.134\), \(|z|<.0258\) including the removed means, and \(\mathbb E|X-\mu|^3/v<.754\). After subtracting the restoration cost \(2(.244)(1.095)q^2 U\), its net saving exceeds \((32/1000)(1.095)q^2U/.958\). The cap comparison from Section 5 now gives the asserted global gap and forces \(U=0\) at every unrestricted optimum.

For an isolated minimizing pair, apply the \(M_2\) bound with the initial \(d<.0411\) box. The positive collinear case violates the singleton budget as before. Two applications give \(d<.0236\) and \(d<.0203\). Every minimizing pair therefore lies in \(a_i\in[.929,1.074]\), \(|b_i|<.044\). In this box the own singleton Hessian is at least \(I/16\). The principal-minor check uses \(|c(a)|<.75\), \(|c'(a)|<1.22\), and \(|c''(a)|<3.6\) for the coefficient \(c(a)\) in Section 4.

In the joint-uniform loss use the active threshold \(r\) in the Hessian formula of Section 4. In that chamber, \(r(y)\le\bar r(y)=\min\{1,(1.074y+.044)/.929\}\). Integrating the negative term gives the factor \(2\int_0^1(\bar r+\bar r^3)dy/.929\), times the uniform bound \(1+2(1+\|\nabla k\|^2)\) for the sum of the two squared directional norms. For the other term in the chain rule, the raw bias derivative satisfies \(\partial_z\phi_a(z)\ge-1/(a+1)\) by minimizing its middle-chamber quadratic and checking the outer chambers. Since \(k\) is the concave geometric mean, the intercept Hessian is \(-y\nabla^2k\succeq0\). After integrating \(y\), the two rows contribute at worst \(-\|\nabla^2 k\|/(1+.929)\) through this term. The exact integral and the two negative bounds give a joint-uniform Hessian bounded below by \(-10I\). The other contributions are convex, so \(qS/16-10q^2>0\) gives strict convexity. Exchange symmetry forces balance and gives the scalar value in Section 4.
