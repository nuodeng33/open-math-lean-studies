# A forest from several cuts in one program

We use the field point, normalized Jacobian and forced-coordinate count of
[PIVOT-GAPS, §§1–3](PIVOT-GAPS.md). In particular the independent-output
and recorded-basis method is due to [A. Khan, §§2–4](https://github.com/akhan343/Mathematics/blob/1be5447aa3b07a81f5e4d00fcbb6f60aa54524fd/polynomial-evaluation/mf25.pdf).
The contribution here is a weighted interval argument that combines degrees
available at different cuts while counting each independent high row at most once.

**Theorem.** For the real same-degree problem,
\[
 \liminf_{m\to\infty}\frac{m^2-d(m)}{m^{3/2}}\ \ge\ \frac{\sqrt 2}{3}.
\]
As in PIVOT-GAPS, the obstruction holds by a nonzero rational polynomial
relation in the output coefficients, in every degree
\(r\ge m^2-cm^{3/2}\) for every fixed \(c<\sqrt 2/3\) and all sufficiently large m.

## 1. Intervals and the two estimates they provide

Take an independent output of degree r, with n effective gates, and set
\(\delta=n^2+1-r\). We work on a sequence with \(n\to\infty\) and
\(\delta=O(n^{3/2})\). Write \(z_i\) for the new pivot at gate i,
\(a_i\) for the larger input degree, \(\ell_i\) for the loss defined in
PIVOT-GAPS §2, and \(R_i\) for the reverse derivative at that gate.
We have \(\sum_i\ell_i\le\delta\). The projection of the coefficient Jacobian
to rows above r has rank at most \(\delta\). Both bounds will be used without
assuming that their costs add.

Put \(b_i=z_i-a_i\), which can be smaller than the other input degree.
For \(\ell_i<i\), (3) of PIVOT-GAPS with \(K=\ell_i+1\) gives
\[
     0<b_i\le z_i/2,\qquad
     \#\{j<i:z_j>b_i\}\le\ell_i .                                  \tag{1}
\]
The upper bound on \(b_i\) uses \(z_i\le 2a_i\).
Also, regardless of the size of the loss,
\(\#\{j<i:z_j>z_i/2\}\le\ell_i\), since this is automatic for \(\ell_i\ge i\).
Hence every pair of new pivots in one half-open doubling interval
\([x,2x)\) charges one unit of loss at the later gate.
In any disjoint collection of such intervals the counts \(n_j\) therefore satisfy
\(\sum_j n_j^2\le n+2\delta\). In particular the number of new pivots
at most r is \(O(\sqrt{(n+\delta)\log(n+1)})\), since \(r\le n^2+1\).
A union of a fixed number of doubling intervals contains \(O(\sqrt{n+\delta})\)
new pivots uniformly in their locations.

Retain gates with \(i\ge n^{7/8},\ \ell_i\le n^{3/4},\ R_i\ne0\).
Only \(o(n)\) gates are omitted. For the last condition, the \(2(i-1)\)
normalized columns of an inactive gate are zero and at most \(\delta\)
normalized columns can vanish. For each retained gate take the interval
\(I_i=(b_i,z_i]\), of length \(a_i\), with weight i.

Let H be the maximum of \(\sum i\) over disjoint subfamilies of these intervals.
Give gate i the integer colors from \(p_i+1\) through \(p_i+i\), where
\(p_i\) is the maximum weight of a disjoint family ending at or before \(b_i\).
There are at most H colors and two intervals sharing a color intersect.
For intersecting intervals \(I_j,I_i\) with \(j<i\), we have \(z_j>b_i\).
Thus by (1) there are at most \(\delta\) such unordered pairs.
Writing \(C_i\) for the colors of i, Cauchy–Schwarz gives
\[
 \begin{split}
 \left(\sum_{i\ {\rm retained}}\sqrt i\right)^2
 &\le H\sum_{c=1}^H\left(\sum_{i:c\in C_i}\frac1{\sqrt i}\right)^2\\
 &=H\sum_{i,j}\frac{|C_i\cap C_j|}{\sqrt{ij}}
 \ \le\ H(n+2\delta).
 \end{split}                                                       \tag{2}
\]
Indeed each term in the double sum is at most one. The left side is
\((4/9+o(1))n^3\).

## 2. A forest lemma

Consider finite edge classes on the real line. Class i consists of all edges
\(\{x,x+a_i\}\) with x in a finite set of diameter at most \(w_i\).
Suppose the lengths are positive and the classes have an ordering such that
\[
                \sum_{j<i}(a_j+w_j)<a_i-w_i .                      \tag{3}
\]
Then the graph on the distinct endpoints is a forest.

To prove this, discard empty classes and induct on the last class i.
Enclose the endpoints of each earlier class j in a closed interval of length
at most \(a_j+w_j\). No connected component of their union can meet both
the left and the right endpoint sets of class i, by (3).
Move each component meeting the right set by \(-a_i\), moving isolated
right endpoints the same way. Fix the other vertices. The last edges
are contracted and each earlier class is translated as a whole, so it
still satisfies its diameter bound. No earlier edges coalesce because
their lengths distinguish the classes and their left endpoints are distinct
within a class. A cycle would give a nonempty closed walk using each of
its surviving edges only once. At least one edge survives since the last
class alone is a matching. Such a walk is impossible by induction.

## 3. Realizing a large chain in the high Jacobian

Fix an integer \(K\ge2\), independent of n.
Take a disjoint interval family attaining H, in spatial order.
Delete one residue class of positions modulo K of smallest total weight.
At least \((1-1/K)H\) weight remains, in blocks of at most \(K-1\)
consecutive positions. For a nonempty block let B be the left endpoint
of the first interval of the block. For every gate i in it use
\[
       w_i=B/(16K),\qquad S_i=\{z_j:j<i,\ r<z_j\le w_i\}.
\]
Here \(j<i\) refers to time in the program, independently of the spatial
order of the chosen intervals.

For the selected classes (3) holds. All intervals from strictly earlier
blocks fit in \((0,B/2]\), since an intervening deleted interval has left
endpoint at most half its right endpoint. Their widths sum to at most
\(B/(32K)\), using \(w_j\le a_j/(16K)\). In the current block all earlier
lengths sum to at most \(b_i-B\), and all widths through i sum to at most
\(B/16\). In total this is strictly less than \(b_i\le a_i\).

Set \(e_i=\deg R_i\). Use the edges
\[
                   \{e_i+s,e_i+a_i+s\},\qquad s\in S_i .
\]
Both endpoints are degrees of elements of the column space of the same
Jacobian. Indeed, take the cut just before gate i. The space U of
PIVOT-GAPS §3 contains \(R_i\) and \(R_i\) times its larger factor.
Multiplication by a representative of pivot s is allowed since \(s\)
already occurs at that cut. Both degrees strictly exceed r.
Distinct degrees yield independent high projections. The forest lemma
thus implies \(\delta\ge\sum |S_i|\).

To lower bound this sum, among \(j<i\) the pivots at most r, those
above \(b_i\), and those in \((B/(16K),B]\) together cost at most
\(O_K(\sqrt{(n+\delta)\log(n+1)})+n^{3/4}=o(i)\), uniformly over
the chosen gates. Use (1) and the doubling interval estimates of §1.
The remaining losses come from \((B,b_i]\).
For each block these intervals fit between its first left endpoint and
its last right endpoint. Different blocks are disjoint and each has
at most K gates, so these losses sum to at most Kn. It follows that
\[
     \delta\ \ge\ (1-o(1))(1-1/K)H-Kn.                              \tag{4}
\]

If \(\delta/n^{3/2}\to C<\infty\), (2) and (4) imply
\((1-1/K)4/9\le 2C^2\). Taking K arbitrarily large gives
\(C\ge\sqrt2/3\). The passage back from n to the original budget m
is exactly as in PIVOT-GAPS §5, since \(n\le m\) and \(r\le n^2+1\).
