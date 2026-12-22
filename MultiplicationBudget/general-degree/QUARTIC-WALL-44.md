# A full hypersurface in the real closure at degree 44

Let $\mathcal R$ be the degree-44 outputs of real programs with at
most seven nonscalar products, and let $\mathcal K$ be the Euclidean
closure at this same degree. First take $Y$ monic with $Y_{43}=0$.
Define a quartic directly from its coefficients by
$$
 t=X^4+aX^2+bX+c,\qquad
 a=Y_{42}/11,\quad b=Y_{41}/11,\quad c=(Y_{40}-55a^2)/11.
$$
Expand uniquely
$$
 Y=t^{11}+\sum_{i=0}^9(P_i+A_iX+B_iX^2) t^i+
                      X^3\sum_{j=0}^9 C_j t^{9-j}.
$$
The $t^{10}$ block is zero by construction and the centering.
The four entries $P_0,P_1,A_0,B_0$ can be restored by free readout.
In particular
$$
        C_0=\Delta=Y_{39}-\frac{10}{11}Y_{42}Y_{41}.
$$

**Hypersurface theorem.** Every target on $\Delta=0$ belongs to
$\mathcal K$. Moreover, if $C_1\ne0$ or $B_9\ne0$ there, it is an
interior point of $\mathcal K$. On a full neighborhood of that
point every target with $\Delta\ne0$ is computed exactly by a
regular real seven-product program. Thus on this hypersurface any
noninterior point has three independent conditions
$$
                         C_0=C_1=B_9=0 .                           \tag{1}
$$
All unspecified entries of $Y$ are arbitrary.

**Cubic approach at the next stratum.** Near a point of (1)
with $C_2\ne0$, every target with $\Delta\ne0$ lacking a regular
real program in the chart below must satisfy
$$
               |\Delta|\asymp |B_9|^3,\qquad
               |C_1|\lesssim |B_9|^{3/2}.                          \tag{2}
$$
Both constants in the comparability are positive. In particular
every differentiable arc crossing $\Delta=0$ transversely at such
a point admits regular programs on a punctured interval on both
sides. The fraction in a radius-$r$ ball there not admitting
these regular programs is $O(r^{5/2})$ as $r\to0$.
None of this asserts that there exists a gap in (2).

The conclusions carry over by the usual leading normalization and
input translation. Neither the hypersurface theorem nor the
estimates compare different multiplication budgets. See the
[further strata](QUARTIC-STRATA-44.md) for two more cases.
Here $C_0$ is the highest cubic-layer coefficient in the chosen
quartic basis. In contrast, for that same quartic the
[cubic remainder test](QUARTIC-POWERS-67.md) uses $C_9$.

## 1. A second family of compact directions

Use the [quartic chart and its lift](QUARTIC-DIRECTIONS-44.md).
In addition to the already certified limits
$$
       l^{11}+U^3(4l^9+p l^8+q l^7),\qquad (p,q)\ne(0,0),          \tag{3}
$$
we use
$$
       l^{11}+d U^2 l^9+U^3(4l^9+p l^8),\qquad (p,d)\ne(0,0),      \tag{4}
$$
over $\mathbb R[l,U]/(U^4)$. For clarity the $d$ in (4) is
a coefficient of the target. All these limiting systems admit
simple, strictly guarded real solutions in the full 39 rows.

For (4) the formal change
$(l,U)\mapsto(\lambda l,|\lambda|^{2/3}U)$, followed by division
by $\lambda^{11}$, sends
$$
             (p,d)\ \longmapsto\
                  (p/\lambda,d/|\lambda|^{2/3}) .
$$
Take $|\lambda|=\max(|p|,|d|^{3/2})$ with the sign chosen to
make the first new coordinate nonnegative. It suffices to verify
the three edges
$$
    (1,x),\quad -1\le x\le1,\qquad
    (x,\pm1),\quad 0\le x\le1 .
$$
[The verifier](quartic_mixed44.py) uses the original 39 equations
and the [Taylor tube test](quartic_pair44.py) of the preceding
paper. It moves the second variable entry from slot 31 to slot 38
and checks the full closed edges using
[57 records](quartic-mixed44.json). The endpoints are in units of
$2^{-18}$ and the centers in units of $10^{-14}$.
The same derivative and pivot checks apply since the system is
unchanged. Run `python -B quartic_mixed44.py` with python-flint
and assertions enabled. See the [replay](quartic-mixed44-replay.txt).
The negative scaling is only used on the limiting ring.

## 2. A weighted necessary condition for misses

Set $y=|C_0|>0$, $\tau=\sqrt[3]{C_0/4}$ and put
$$
  L_1=4|C_1|/y,\qquad L_2=\sqrt{4|C_2|/y},\qquad
  M=4|B_9|^{3/2}/y .
$$
For the remaining data write
$$
\begin{aligned}
 Z=\max\bigg\{&
        |\tau|^{12/5},\ |a|^{3/4}|\tau|^{3/2},
        |b|^{1/2}|\tau|^{3/2},\ |c|^{3/8}|\tau|^{3/2},\\
    &\max_{2\le i\le9}|P_i|^{1/(11-i)},\
     \max_{1\le i\le9}\Big(\frac{|A_i|}{|\tau|}\Big)^{3/(31-3i)},\\
    &\max_{1\le i\le8}\Big(\frac{|B_i|}{\tau^2}\Big)^{3/(29-3i)},\
     \max_{3\le j\le9}\Big(\frac{4|C_j|}{y}\Big)^{1/j}
                                                   \bigg\}.
\end{aligned}                                                        \tag{5}
$$
There is a universal constant $K$ such that in the absence of
a regular program,
$$
 \boxed{\quad
 \max(L_1,L_2)\le K\max(Z,M),\qquad
 \max(L_1,M)\le K\max(Z,L_2).
 \quad}                                                           \tag{6}
$$

To prove the first inequality by contradiction take a sequence
on which $N=\max(L_1,L_2)$ divided by $\max(Z,M)$ tends to
infinity. Use the scaled basis
$$
       l=t/N,\qquad U=\tau X/N^{2/3},\qquad \mathcal Y=Y/N^{11}.
$$
Its multiplication rule is
$$
 U^4=\frac{\tau^4}{N^{5/3}}l
   -\frac{a\tau^2}{N^{4/3}}U^2
   -\frac{b\tau^3}{N^2}U-\frac{c\tau^4}{N^{8/3}} .
$$
Each coefficient tends to zero by (5). In $\mathcal Y$ the
entries from $P_i,A_i,B_i,C_j$ are respectively
$$
 \frac{P_i}{N^{11-i}},\qquad
 \frac{A_i}{\tau N^{(31-3i)/3}},\qquad
 \frac{B_i}{\tau^2 N^{(29-3i)/3}},\qquad
 \frac{4C_j}{C_0 N^j} .                                           \tag{7}
$$
Ignore the four free readouts. The entries indexed in (5) tend
to zero, as does that from $B_9$ since its magnitude is
$(M/N)^{2/3}$. The $C_0$ entry is 4 and the $C_1,C_2$ entries
are bounded by one with at least one of modulus one. Take a
converging subsequence. The limit is (3) and has an invertible
solution in the full coordinate map. Thus by the implicit
function theorem all sufficiently late members have genuine
regular seven-product programs.

For precision about the last step, $l$ now has leading coefficient
$1/N$ and the leading coefficient of $U$ is $\tau/N^{2/3}$.
Both are nonzero at each finite step. They still give the triangular
basis of the prescribed degrees. The product construction in the
cited chart uses only the displayed multiplication rule and
$E=\langle1,l,U,U^2\rangle$, so it applies directly. A fixed
basis at any one such target also parametrizes a neighborhood of
that target. No compactness of the physical program coefficients
after inverse scaling is required.

For the other inequality use $N=\max(L_1,M)$. Now the $C_2$
entry tends to zero while the $B_9,C_1$ entries have at least
one modulus equal to one. Apply (4) instead. Both contradictions
hold with the data allowed to vary arbitrarily, giving (6).

## 3. The hypersurface and the thickness at its next stratum

On any compact set with $0<y\le1$, all entries in (5) are
$O(y^{-2/5})$. The largest possible exponent comes from
$i=8$ in the $B_i$ list. The second inequality of (6) gives
$$
         |C_1|+|B_9|^{3/2}
               \lesssim y^{3/5}+\sqrt{y|C_2|}.                    \tag{8}
$$
Thus near $C_0=0$ with $C_1$ or $B_9$ nonzero, every point
off the hypersurface has a regular program. Its closure contains
the whole neighborhood. The remaining points of $C_0=0$ are
limits of these interior points by freely varying $C_1$.
This proves the hypersurface theorem.

Indeed the displayed coefficient expansion is an invertible
triangular change on the centered monic slice. First determine
$a,b,c$ from the three highest free original coefficients, then
expand the remainder in $X^i t^j$ by descending degree. This
also proves the independence in (1).

At a point of (1) with $C_2\ne0$ one has
$L_2\asymp y^{-1/2}$ and $Z/L_2\to0$ in the neighborhood.
Both inequalities in (6) now force $M\asymp L_2$ and
$L_1=O(L_2)$, giving (2). Along a transverse arc $y$ would
be of first order while $B_9$ is at most of first order.
This contradicts $y=O(|B_9|^3)$ for sufficiently small nonzero
arc parameter. In a radius-$r$ ball $|B_9|=O(r)$, hence (2)
forces $y=O(r^3)$ and $|C_1|=O(r^{3/2})$. By the smooth
coordinate change the fractional volume is
$O(r^{3-1}r^{3/2-1})=O(r^{5/2})$. The set $C_0=0$ itself
is null. Restoring the leading and translation coordinates is
a local smooth change of variables, preserving these estimates.

More generally in a fixed bounded set of the centered monic slice the volume of the part
with $0<y\le\delta$ lacking a regular program is
$O(\delta^{11/6})$. Indeed (8) confines $C_1$ and $B_9$ to
intervals of sizes $O(y^{1/2})$ and $O(y^{1/3})$ respectively.
Integrate in the three independent coordinates.

## 4. Directions at all quartic powers

Let $Y$ now be near $Q^{11}$ for a fixed real quartic $Q$,
with coefficient distance at most $r$. Normalize $Q$ to monic
centered form first and apply the same transformation to the
target, then center and normalize the latter. All entries
$P_i,A_i,B_i,C_j$ are $O(r)$ while $a,b,c$ stay bounded.
For $C_0\ne0$ define
$$
         E_r=|B_8|^{3/5}y^{3/5}+r^{1/3}y^{2/3}.
$$
On this neighborhood $yZ=O(E_r)$. In fact the $B_8$ term is
shown separately. With $r$ enlarged by a fixed factor, $y\le r$.
In the remaining $B_i$ terms the largest negative exponent
of $y$ in $Z$ is $1/4$, as it is for the $A_i$ terms.
The $C_j$ terms are at most a constant times $(r/y)^{1/3}$.
Thus for misses (6) yields
$$
\begin{aligned}
 |C_1|+\sqrt{y|C_2|}&\lesssim |B_9|^{3/2}+E_r,\\
 |C_1|+|B_9|^{3/2}&\lesssim \sqrt{y|C_2|}+E_r .                      \tag{9}
\end{aligned}
$$
In particular $|C_1|=O(\sqrt{ry})$, since
$r^{3/5} y^{3/5}=O(\sqrt{ry})$ and $y=O(r)$.
If $y=o(r)$ and $|C_2|\asymp r$, then
$E_r=o(\sqrt{ry})$, so (9) forces
$$
            |B_9|^3\asymp ry,\qquad y=O(r^2),
                  \qquad |C_1|=O(r^{3/2}).                        \tag{10}
$$

There are also consequences on direction slices. For a direction
$D$ at $Q^{11}$ use the normalized center as above and denote
by $d_j$ the coefficient of $X^3Q^{9-j}$ and by $b_9$ that of
$X^2Q^9$ in $D$. Centering and normalizing the target do not
change these first derivatives. The corrections are multiples
of $Q^{11}$ and $Q^{10}Q'$. Replacing $Q$ by the quartic
$t$ of the perturbed target changes the pure eleventh power
to first order only by a multiple of $Q^{10}$ times a quadratic.
Thus along $Q^{11}+sD$ one has
$$
           C_j=s d_j+O(s^2),\qquad B_9=s b_9+O(s^2).
$$

* If $d_0=0,\ d_1\ne0$, all directions sufficiently close to this
  direction and all sufficiently small nonzero steps give targets
  in the interior of $\mathcal K$. Off $C_0=0$ this follows by
  $|C_1|=O(\sqrt{ry})$ on a sequence of misses with directions
  tending to $D$, and on the wall by the hypersurface theorem.
* If $d_0=d_1=d_2=0$ and $b_9\ne0$, the same interior conclusion
  holds within that direction slice, for all sufficiently small
  nonzero steps. Here $y,|C_2|=O(s^2)$ so (9) would give
  $|B_9|^{3/2}=O(|s|^{5/3})$, impossible. This argument also
  covers twice differentiable arcs tangent to such a direction.

In either direction slice the fraction of **regular programs**
in shrinking balls in the slice tends to one, and this remains
true if one additionally restricts the coefficient of $X^3 Q^0$
in $D$ to zero. Here fraction refers to volume of targets admitting
a regular program. The slices are given respectively by $d_0=0$
and $d_0=d_1=d_2=0$. To see the assertion, the exclusions
$d_1=0$ in the first case and $b_9=0$ in the second are proper
linear conditions. Also $C_0$ is nonzero for almost every
point in each slice. Indeed it is rational after centering and
normalizing, and the direction
$D=(X+X^2)Q^{10}+X^2Q^9$ gives by binomial expansion
$C_0=-10s^2/11+O(s^3)$ in both slices, including the extra
restriction. For almost every fixed direction the rational
function in $s$ is therefore not identically zero and is
nonzero on a small punctured interval. The preceding two
conclusions give a regular program there. Apply bounded
convergence to the indicator on the rescaled unit ball in
the slice. The statements give no decision on the full
degree-44 real closure.
