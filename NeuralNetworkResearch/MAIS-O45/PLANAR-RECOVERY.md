# Exact finite-width slices and the large-width boundary for four signed axes

Consider part (1) of [MAIS-O45](https://github.com/Math-for-AI-Safety/MAIS/blob/8f6a4a6fbbdb636935e6b60e216233e4cf0101c7/open-problems/MAIS-O45.md), with its nonnegative encoder, unit-ball atoms and injective recovery requirement. The parameter domain is \(d\ge4,\ \alpha>0,\ 0<\varepsilon<1/2\). Write \(\tau=\alpha/2,\ \beta=\arccos(1-\varepsilon),\ q=1-S\). Angles in this note are in radians. All claims hold for every \(0<S<1\).

| Parameters | Conclusion |
|---|---|
| \(d=4,5,6,\quad 1\le\tau<\sqrt2\) | Recovery holds exactly when \(\beta\ge\pi/4\), equivalently \(\varepsilon\ge1-1/\sqrt2\). At \(d=4\) the unique optimal directions are the four quadrant diagonals, up to permutation. |
| Every \(d\ge7,\quad 1\le\tau<\sqrt2\) | For each fixed \(S,\tau,d\) there is a tolerance **strictly below** \(\pi/4\) at which every optimum recovers. Hence seven is the smallest width admitting any improvement over the \(45^\circ\) recovery threshold. |
| Every \(d\ge4,\quad 1\le\tau<\sqrt2,\quad \beta\ge\pi/4\) | Every optimum recovers. |
| Every \(d\ge4,\quad \tau\ge\min\{\sqrt2,1/(1-\varepsilon)\}\) | Recovery fails, including equality. |
| \(\tau<\min\{\sqrt2,1/(1-\varepsilon)\}\) | There is an explicit \(d_0(\tau,\varepsilon)\), **independent of \(S\)**, such that every \(d\ge d_0\) recovers. |

Thus the last two rows give a sharp width-asymptotic boundary. They do not assume monotonicity of recovery in finite width. Finite widths with \(\tau<1\), and some intermediate widths with \(1\le\tau<\sqrt2,\ \beta<\pi/4\), remain unclassified here.

## 1. Active directions separate by quadrant above unit threshold

For \(h=(X_1-X_2,X_3-X_4)\), let \(G_D(h)\) denote the reduction in squared loss compared with the zero code. The supremum over all unit directions, allowing an atom parallel to each \(h\), is
\[
G_\circ(h)=(\|h\|-\tau)_+^2 .
\]
Indeed \(\|Da\|\le\|a\|_1\), and a unit atom parallel to \(h\) achieves the bound. For \(r=\|h\|>\tau\), equality requires a positive multiple of \(h\) as represented vector and equality in this triangle inequality. Thus some column must be the unit direction of \(h\). For every finite dictionary and \(\tau<\sqrt2\) there is an interior point of the square of norm \(>\tau\) with a different direction from every atom. Adding its unit direction strictly improves the gain at that point and on a neighborhood by continuity. The activation distribution has positive density there. Applying this to an optimal dictionary shows strict improvement of the optimal objective at every width increment. Optima exist by compactness, since comparison with the zero code bounds an optimal code by \(\|a\|_1\le2/\alpha\).

In particular at an optimum every column is indispensable (deleting it strictly decreases expected gain), with no duplicates or zeros. Every column has unit length. Otherwise normalizing that column decreases the code penalty strictly wherever deleting the column causes a strict loss, a set of positive probability. Let \(u_j\) denote the distinct unit atoms henceforth. For any optimal code put \(z=\sum a_j u_j,\ y=h-z\). Coordinate optimality gives \(u_j\cdot y\le\tau\), with equality for used atoms. Since \(y\cdot z=\tau\sum a_j\ge0\), \(\|y\|\le\|h\|\).

Suppose \(1\le\tau<\sqrt2\). Every used direction is within \(\arccos(\tau/\|y\|)\le\pi/4\) of \(y\), since \(\|y\|\le\sqrt2\). The pairwise inner products of used atoms are nonnegative, and a used \(u_j\) therefore satisfies
\[
u_j\cdot h=\tau+u_j\cdot z\ge\tau+a_j>\tau .
\]
On the square, this is impossible unless \(u_j\) and \(h\) lie in the same open quadrant. Axis-supported samples never activate. Every pointwise optimization separates by quadrant, including for dictionaries after deleting or rotating columns. The two coordinates of \(h\) are independent. Each has atom \(S^2\) at zero and even density \(q(1-q|t|)\) on \((-1,1)\). Reflection and coordinate swap therefore identify the four quadrant objectives. In particular, permuting entire fitted quadrant configurations by square symmetries preserves optimality.

## 2. The single-atom optimum and occupancy of all four quadrants

In the positive quadrant write \(u=(a,b)=(\cos\theta,\sin\theta)\), \(p=a+b,\ k=ab=(p^2-1)/2,\ c=p-\tau\). Its single-atom gain is \((u\cdot h-\tau)_+^2\). The expected gain vanishes for \(c\le0\). Otherwise \(a,b>0\), and \(c\le\min(a,b)\) because \(a,b\le1\le\tau\). In deficit coordinates \(v=1-h_1,\ w=1-h_2\) the positive region is precisely the triangle \(av+bw<c\), with density \(q^2(S+qv)(S+qw)\). Integration yields
\[
H(\theta)=q^2\left[\frac{S^2c^4}{12k}
+\frac{Sq\,p c^5}{60 k^2}+\frac{q^2c^6}{360 k^2}\right].
\]
For example, substituting \(v=cV/a,\ w=cW/b\) leaves integrals of \(V^i W^j(1-V-W)^2\) on the unit simplex, equal to \(i!j!2!/(i+j+4)!\). All three terms strictly increase with \(p>\tau\). For the first this follows from \(4(p^2-1)-2p(p-\tau)>0\); for the other two use \(5(p^2-1)-4p(p-\tau)=p^2+4p\tau-5>0\). Thus \(H\) has its unique maximum \(H_*>0\) at the diagonal.

Every optimum for \(d\ge4\) occupies all four quadrants. If a quadrant were empty, another would contain two or more indispensable atoms. For an atom \(u_j\) there, deletion costs at most its standalone gain pointwise. Indeed, setting its coefficient to zero in an optimal code loses at most
\[
2a_j(u_j\cdot h-\tau)-a_j^2-2a_j\sum_{i\ne j}a_i\,u_i\cdot u_j
\le (u_j\cdot h-\tau)_+^2 .
\]
The inequality uses the quadrant property for positive coefficients; if \(a_j=0\) the loss is zero. A repeated quadrant contains a nondiagonal atom because atoms are distinct. Deleting that atom costs at most \(H(\theta)<H_*\), while a diagonal in the empty quadrant gains \(H_*\). The strict improvement is impossible. A quadrant containing only one atom must place it on the diagonal by the same formula. In particular \(d=4\) gives exactly the four diagonals.

## 3. Where the extreme rays of each optimal quadrant must lie

Measure angles inside each quadrant after carrying it to the positive quadrant by a square symmetry. Let \(\theta_-\) and \(\theta_+\) be the smallest and largest angles of its atoms. Put \(\theta_0=\arccos(1/\tau)\). Then
\[
\boxed{\qquad \theta_0<\theta_-\le\pi/4\le\theta_+<\pi/2-\theta_0 .\qquad}
\]

First, if an optimum uses an atom then \(\|h\|>\tau\). The square therefore gives \(\theta_0<\arg h<\pi/2-\theta_0\) in this quadrant. Suppose \(u=(\cos\theta_-,\sin\theta_-)\) has \(\theta_-\le\theta_0\), and set \(u^\perp=(-\sin\theta_-,\cos\theta_-)\). If it is the sole used atom, \(y\cdot u^\perp=h\cdot u^\perp>0\). If another atom is used it has angle \(\theta_-+\delta\) with \(\delta>0\). Both support equations \(u\cdot y=u'\cdot y=\tau\) force \(y\cdot u^\perp=\tau\tan(\delta/2)>0\). Substituting the old optimal code into the gain after rotating \(u\) counterclockwise gives first variation \(2a_j\, y\cdot u^\perp\). It is positive wherever the atom is used, on a set of positive probability by indispensability. Thus a small positive rotation improves the expected gain, a contradiction. Reflection proves the upper strict bound. In these rotation arguments the code bound from §1 makes the pointwise second-order Taylor error uniform. A measurable optimal code can also be obtained directly: for distinct unit directions the active support equations cut the unit circle in at most two points, and distinct co-used directions in an open quadrant are linearly independent. The optimal represented vector is unique by strict convexity in that vector, and the support equations then determine the code.

For the middle inequalities, take the largest-angle atom \(u\), put \(u^\perp=(-u_2,u_1)\), and \(b_0=(u\cdot h-\tau)_+\). Its singleton rotation derivative is \(2b_0 h\cdot u^\perp\). The full gain admits a first variation at least this large pointwise when rotating \(u\) counterclockwise within its quadrant. To see this for \(h\) in the same quadrant, consider the following two cases.

* If \(h\cdot u^\perp\ge0\) and \(b_0>0\), the singleton code satisfies every constraint in this quadrant. Its residual is \(\tau u+(h\cdot u^\perp)u^\perp\), and every other atom has negative \(u^\perp\) component. The restricted and global coding optima agree by §1. If \(b_0=0\), the atom cannot be used and both variations vanish.
* If \(h\cdot u^\perp<0\) and the atom is used, \(a_j\le b_0\) by \(u\cdot h\ge\tau+a_j\). Also \(y\cdot u^\perp\ge h\cdot u^\perp\), since all other used directions have nonpositive \(u^\perp\) component. Hence \(a_j y\cdot u^\perp\ge b_0 h\cdot u^\perp\). If the atom is unused, zero already bounds the singleton variation from above.

In other quadrants both variations vanish. If \(\theta_+<\pi/4\), the singleton derivative has strictly positive expectation by §2, since an indispensable atom has \(p>\tau\). The admissible rotation would strictly improve the objective. This gives \(\theta_+\ge\pi/4\), and reflection gives \(\theta_-\le\pi/4\).

When \(\beta\ge\pi/4\), assign each signed axis to the quadrant immediately counterclockwise from it. The extreme ray nearest that axis qualifies, and the four assignments use different quadrants. When \(\beta\le\theta_0\), the strict outer inequalities exclude every qualifying direction, including at equality. If \(\tau\ge\sqrt2\), the zero dictionary is optimal by the oracle bound. These facts prove both all-width conclusions in the table.

For \(4\le d\le6\) at most two quadrants have more than one atom. Permute whole quadrant configurations so that two singleton quadrants are adjacent. They each contain only the diagonal. The signed axis between them has no qualifying atom when \(\beta<\pi/4\). This exhibits a failing optimum and completes the finite-width classification stated above.

## 4. The seven-atom switch for \(1\le\tau<\sqrt2\)

In an optimal quadrant with at least two atoms the extreme angles **strictly** straddle the diagonal. It suffices to rule out a rightmost diagonal \(t\). Near the corner \((1,1)\) only \(t\) is used, since on the diagonal the residual is \(\tau t\), strictly inside every other support constraint. Choose an interior point \(h_1\) where a different atom \(u\) is used, and a point \(h_0\) in that corner neighborhood larger than \(h_1\) in both coordinates. Throughout their segment \(u\cdot h\ge u\cdot h_1>\tau\), so the zero code never optimizes. The unique optimal code varies continuously (compactness and uniqueness from §3). Therefore at some point \(t\) and another direction are both used: otherwise the connected segment would be covered by the two disjoint closed sets where the coefficient of \(t\) vanishes or where all the other coefficients vanish. Hence both coefficients are positive on an open patch. There \(y\cdot t^\perp<0\) by the two support equations, and \(h\cdot t^\perp<y\cdot t^\perp\) by the other atom's strictly negative \(t^\perp\) component. The derivative comparison in §3 is strict on this patch. The singleton diagonal has derivative zero, so counterclockwise rotation strictly improves the expected gain. The leftmost case follows by reflection. The same argument applies to any optimum of the isolated quadrant with two allowed atoms: it strictly improves on the one-atom optimum by adding an input-aligned atom as in §1, so both atoms are indispensable.

Write \(H_2\) for the best two-atom gain in one quadrant and \(t\) for its singleton diagonal optimum. A globally optimal dictionary cannot simultaneously have a singleton quadrant and a quadrant with at least three atoms. To prove this, consider the latter quadrant; by reflecting coordinates if necessary, it has two leftmost successive rays \(u,v\) in the order \(u<v\le t\), where inequalities compare angles. This choice exists by the middle inequalities of §3 and the presence of at least three distinct atoms. For two rays set
\[
\Delta(u\mid v)=\mathbb E[G_{\{u,v\}}(h)-G_{\{v\}}(h)]
\]
using just the positive-quadrant contribution. The cost of removing the extreme \(u\) from the full quadrant is precisely \(\Delta(u\mid v)\). Here are details of this localization.

* For inputs at angle at most \(v\), deleting \(u\) leaves \(v\) alone sufficient: if \(v\cdot h>\tau\) its singleton residual satisfies every constraint to its right by the reflected singleton argument of §3; otherwise no remaining atom qualifies. With \(u\) present, any optimal code using it either uses it alone or uses it with \(v\). Indeed a co-used ray farther right than \(v\) would give \(v\cdot y>\tau\), since the residual points along the bisector of its two supporting rays. If \(u\) is unused, the previously described singleton code suffices.
* For inputs at angle greater than \(v\), \(u\) cannot be used with \(v\), since \(h=y+z\) would lie in the cone they span. It cannot be used with a farther ray by the intervening constraint. It cannot be used alone either: writing \(g=\angle(v)-\angle(u)>0\), its singleton residual would have perpendicular component \(h\cdot u^\perp=(u\cdot h)\tan(\arg h-\arg u)>\tau\tan(g/2)\), violating \(v\cdot y\le\tau\). The same holds in the two-atom dictionary, so both deletion costs vanish.

The rotation comparison of §3 applied to \(\{u,v\}\) gives
\[
\Delta(u\mid v)\ \le\ \Delta(u\mid t)\ <\ H_2-H_* .
\]
For the weak inequality, rotate the rightmost \(v\) toward \(t\); the two-atom gain has derivative at least the singleton gain derivative along the entire interval. More explicitly the finite-dimensional coding optimum with distinct rays has derivative \(2a_v\, y\cdot v^\perp\) by evaluating the objective at the old and new optimal codes and using their continuity. Uniform code bounds justify integrating this derivative in \(h\). For the strict inequality, \(\{u,t\}\) cannot be an optimum of the two-atom problem by strict straddling. Moving the slot freed by deleting \(u\) into the singleton quadrant and refitting its two atoms therefore produces a strict improvement.

At \(d=7\) it follows that the occupancies are \(2,2,2,1\). For \(d\ge8\) every quadrant has at least two atoms. When there is at most one singleton quadrant, each signed axis borders a nonsingleton quadrant. In that quadrant one extreme ray is **strictly** closer to the axis than \(\pi/4\). The four open caps of radius \(\pi/4\) are disjoint, so this gives an injective match for each optimum at some tolerance below \(\pi/4\). To make the tolerance common to all optima, use the continuous function
\[
D\longmapsto\max_{\text{signed axes }e}\ \min_j\arccos(e\cdot D_j)
\]
on the compact set of optimal dictionaries (all columns are unit). It is everywhere strictly below \(\pi/4\), and attains its maximum. This proves the stated sharp minimum width.

## 5. Uniform recovery above an explicit width

Assume \(0<\tau<\min(\sqrt2,\sec\beta)\). Let \(\theta_* = 0\) for \(\tau<1\) and \(\theta_*=\arccos(1/\tau)\) otherwise. Pick angles
\[
\theta_*<\phi<b<\min(\beta,\pi/4),\qquad \sigma=(b-\phi)/2 .
\]
For an explicit choice, trisect the interval from \(\theta_*\) to \(\min(\beta,\pi/4)\) at \(\phi,b\). Let
\[
R=(\tau+\sec\phi)/2,\qquad (x_*,y_*)=R(\cos\phi,\sin\phi).
\]
This point is interior to the positive quadrant of the square and \(R>\tau\). Set
\[
\delta=\tfrac12\min\{x_*,y_*,1-x_*,1-y_*,R-\tau,R\sin\sigma\},
\quad r_-=R-\delta,\quad \kappa=\cos\sigma,
\]
\[
C=\pi\delta^2(1-x_*-\delta)(1-y_*-\delta)
\left[(r_--\tau)^2-(r_--\tau/\kappa)_+^2\right]>0.
\]

If a dictionary fails recovery at tolerance \(\beta\), some signed axis lacks an atom within angle \(b\), since these four closed smaller caps are disjoint. Rotate that axis to \(e_1\) by a square symmetry. In the ball of radius \(\delta\) about \((x_*,y_*)\), every unit input direction \(v=h/\|h\|\) has angle at most \(\phi+\sigma=b-\sigma\) from \(e_1\). Thus \(v\cdot D_j\le\kappa\) for every column, even allowing lengths below one. If \(s=v\cdot Da\ge0\), then \(\|a\|_1\ge s/\kappa\) and \(\|Da\|\ge s\). Negative \(s\) gives no improvement. Maximizing over \(s\) bounds \(G_D(h)\le(\|h\|-\tau/\kappa)_+^2\). The difference from \(G_\circ\) is increasing for radii \(>\tau\). The ball has density at least \(q^2(1-x_*-\delta)(1-y_*-\delta)\). Hence every failing dictionary has expected oracle deficit at least \(q^2 C\).

For \(N=4\lfloor d/4\rfloor\), take the regular \(N\)-gon of unit directions including the four signed axes, padded with zeros. The oracle deficit vanishes on the coordinate axes. Everywhere else a single atom within angle \(\pi/N\) of \(h\) gives deficit at most
\[
(\|h\|-\tau)_+^2-(\|h\|\cos(\pi/N)-\tau)_+^2
\le 2\|h\|^2[1-\cos(\pi/N)]\le4[1-\cos(\pi/N)] .
\]
The probability off the axes is \((1-S^2)^2\le4q^2\). Consequently every global optimum recovers whenever
\[
\boxed{\quad 16[1-\cos(\pi/N)]<C,\qquad N=4\lfloor d/4\rfloor .\quad}
\]
In particular the trisection choice above gives the sufficient integer width
\[
d_0=4\left(1+\left\lfloor\frac{\pi}{\sqrt{2C}}\right\rfloor\right).
\]
For \(d\ge d_0\), one has \(N\ge d_0>\sqrt8\,\pi/\sqrt C\), and \(16[1-\cos(\pi/N)]\le8\pi^2/N^2<C\). All choices depend only on \((\tau,\varepsilon)\); the positive factor \(q^2\) cancels. This proves the width-asymptotic assertion, including at \(\tau=1\).

For a numerical-width consequence with exact margins, set \(\alpha=2,\ \varepsilon=1/4\). For **every** \(S\in(0,1)\), widths \(4,5,6\) fail, whereas every \(d\ge65536\) recovers. Indeed, the caps with \(\cos\beta=3/4\) are themselves disjoint. When the missing axis is \(e_1\), use the rectangle
\[
h_1\in[24/25,49/50],\qquad h_2\in[2/5,12/25].
\]
Its input radii are at least \(26/25\) and its angles at most \(\arctan(1/2)<\beta\). On it every atom has alignment with the input direction at most \(\cos(\beta-\arctan(1/2))=(6+\sqrt7)/(4\sqrt5)<39/40\), using \(\sqrt7<8/3,\ \sqrt5>20/9\). The rectangle's probability is at least \(q^2(1/50)(2/25)(1/50)(13/25)\). After cancelling \(q^2\), the resulting lower bound on oracle deficit exceeds the regular polygon bound by the exact inequality
\[
\frac{1}{50}\frac{2}{25}\frac{1}{50}\frac{13}{25}
\left[\frac1{25^2}-\left(\frac{26}{25}-\frac{40}{39}\right)^2\right]
>\frac{80}{65536^2}>\frac{8\pi^2}{65536^2}.
\]
Here \(16(1-\cos(\pi/N))\le8\pi^2/N^2\). The demonstration gives no claim that \(65536\) is the first successful width at this tolerance.
