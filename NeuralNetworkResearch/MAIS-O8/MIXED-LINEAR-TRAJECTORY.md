# O8 — exclusion of mixed contacts by a linear trajectory

Consider exactly two surviving units in the
[length-five mixed case](MIXED-QUADRATIC-APPROACH.md), at any
fixed finite initial width, $0<\varepsilon<110/239$ and with
an absolutely continuous initialization. The units converge
to finite parameters with negative readouts on a tail, both
ties recur and the limiting hidden vectors are
\[
    h_1(48,-5,-16),\qquad h_2(118,-9,-25),\qquad h_1,h_2>0.
\]
Use the original simultaneous logistic step. Write $C$ for
the **unscaled** activation Gram with the factor $1/4$
as in that note.

**Theorem.** For every fixed $R<\infty$ there are $K<\infty$
and $\eta_0>0$ such that for each fixed $0<\eta<\eta_0$ the
above event with
\[
                  \|C\|\le R,\qquad h_2\ge K\sqrt\eta          \tag{1}
\]
is null. There is no lower bound on $h_1$ and no assumption
on either sign itinerary or on separation of decay rates.
In particular this excludes arbitrarily switching mixed
pairs on every bounded range with $h_2$ bounded away from
zero at sufficiently small fixed step. The step can depend
on that range. The theorem alone does not settle smaller
$h_2$ at a given step.

We match the nonlinear trajectory to an exact solution
of the linear equations with the same prescribed masks.
A nonzero normal coordinate of this solution cannot stay
at the squared decay scale with positive frequency. The
quadratic logistic term forces precisely that behavior
at the close approaches of the nonlinear trajectory.
The signs used for the linear solution need not be valid
signs of that solution.

## 1. A density lemma for products of matrices

Let $y_{i+1}=M_i y_i$ in finite dimension, with the $M_i$
in a finite set of invertible matrices. Suppose for every
late $i$ and $n\ge0$ that
\[
 \|(M_{i+n-1}\cdots M_i)^{-1}\|\le C_* e^{\beta n},\qquad
        0<r_{i+n}\le C_* e^{-\alpha n}r_i,\qquad \alpha>\beta .
\]
Fix a subspace $S$. The times such that
\[
             a r_i\le \operatorname{dist}(y_i,S)\le b r_i      \tag{2}
\]
have zero upper density for any $0<a\le b<\infty$.

Suppose instead they have positive upper density.
Among subspaces $V\subset S$ (including $S$) choose one of
least dimension for which a positive-upper-density subset of
these times satisfies $\operatorname{dist}(y_i,V)\le B r_i$
for some finite $B$. For any integer $L$ we can find a
**single** word of length $n\ge L$ taking such times into
such times on a set of starts of positive upper density.
Indeed in arbitrarily long prefixes of length $m$ containing
at least $\delta m$ selected times, take the gaps to the
$L$-th following selected time. Discard the last $L$ starts.
The gap sum is at most $Lm$, so at most $\delta m/2$ exceed
$2L/\delta$. Use the finite pigeonhole principle on the
remaining words. This is the selection in
[the contact rank argument](MIXED-CONTACT-RANK.md#3-a-returning-subspace-in-at-most-five-reductions).

For this fixed product $M$, those starts have distance
$O_M(r_i)$ from $V\cap M^{-1}V$. Indeed both distances to
the two subspaces have that bound. The sum of the distances
has a positive minimum on the unit sphere perpendicular
to their intersection, unless that sphere is empty.
Minimality now forces $MV=V$. But then
\[
  a r_i\le \operatorname{dist}(y_i,V)
       \le C_* e^{\beta n}\operatorname{dist}(y_{i+n},V)
       \le C_*^2 B e^{-(\alpha-\beta)n} r_i .
\]
Choose $L$ large **after** $V,B$ have been fixed, an
impossibility. There is no uniform angle assumption on
different words.

## 2. Uniform sizes on the two rays

Use actual weighted half-gradients and the coordinates of
[the individual estimates](MIXED-QUADRATIC-APPROACH.md#1-estimates-along-each-trajectory).
In particular $A_j=-a_j>0$, $D_j$ measures the negative
projection on the transverse gradient of size $b_j$,
$Z_j$ the unit-normal coordinate, and $T_j$ the displacement
along the ray. Let $X$ consist of all eight displacement
coordinates, in two row blocks. Set
\[
 \begin{split}
   c&=C_{12}\asymp h_1 h_2,\qquad S=h_1 A_1+h_2 A_2,\\
   P_j&=A_j S,\qquad R_j=P_j+h_j\|A\|^2 .
 \end{split}
\]
We reuse $S$ for this scalar only after §1. Heights are
bounded above by the cap, while all constants in estimates
below are independent of their positive lower bounds.
Tail starts can depend on the actual endpoint and step.
From the cited estimates and the
[componentwise comparison](UNIFORM-TWO-BOUNDED-ROWS.md#3-two-individual-scales)
there is a constant $d\asymp\eta$ on each trajectory with
\[
 \|X^{(j)}\|\le C' A_j,\quad D_j\asymp A_j,\quad
 c A_{3-j}\le C' A_j,\quad |Z_j|\le C'\eta A_j,\quad
                  A'_j/A_j=1-d+O(\eta^2).                     \tag{3}
\]
Here $X^{(j)}$ is row $j$ of the displacement. An upper
bound denoted by $C'$ can increase between uses. The
fixed-sign estimates used for (3) precede the word counts.
Write $B=\operatorname{diag}(b_1,b_2)$ and
\[
            G=\begin{pmatrix}-C&-B\\-B&0\end{pmatrix}
\]
on $(A,D)$, extended by zero on both normals and ray
coordinates. If $-\lambda$ is its least eigenvalue, then
\[
                        d=\eta\lambda+O(\eta^2).               \tag{4}
\]
Indeed $D_j-D'_j=\eta(b_j+o(1))A_j$ and summation of
(3) into the future gives
$D_j/A_j=\eta b_j/d+O(\eta)$ on the tail. Thus the same
ratio estimate holds for $D'_j/D_j$. The equation for
$(A,D)$ is multiplication by $I+\eta G$ up to errors
$O(\eta^2 A_j)$ in row $j$, by the normal bound and
arbitrary late reset at fixed positive $c$. There is a
positive eigenvector of $G$ for $-\lambda$ on these four
coordinates. Maximize the quadratic form of $-G$ on the
unit sphere, take entrywise absolute values and use
connectedness. Comparing the two ratio estimates after
projection gives (4), including at very small $c$.

We will use
\[
 h_2 A_1\le C' S,\qquad cR_2\le C'R_1,\qquad
              R_1\le C'(1+h_2^{-2})P_1 .                     \tag{5}
\]
For the first, $b_2>b_1$ by the
[explicit gradients](MIXED-WEAK-RETURN.md#1-realizing-the-coefficients)
and $\lambda\ge b_2$. The first-row equation gives
\[
 c A_2/A_1=d/\eta-C_{11}-b_1^2/(d/\eta)+O(\eta).
\]
When $h_1$ is small this is bounded below by a positive
constant since $C_{11}=O(h_1^2)$. Otherwise use the
height upper bound directly. The second inequality follows
from $cA_2\le C'A_1$ and $c h_2\le C'h_1$.
For the third, $P_1\ge h_1 A_1^2$ and
$P_1\ge h_2 A_1 A_2\ge k h_1 h_2^2 A_2^2$.

## 3. Matching the actual trajectory to a linear one

Put $c_{j,i}=\alpha_j-\mathbf1_{\{Z_{j,i}>0\}}$ with
$(\alpha_1,\alpha_2)=(1/2,2/3)$. Let $J_j$ be the symmetric
coupling between $A_j,Z_j$ of strength $\tau_j$ (the size
of the jump), zero elsewhere. For the prescribed signs at
time $i$ write
\[
 X_{i+1}=M_i X_i+e_i,\qquad M_i=I+\eta(G+\sum_j c_{j,i}J_j).
\]
These are derivatives of the actual mask extensions.
Suppressing the time index, one has
\[
     \|e^{(j)}\|\le C'\eta R_j,\qquad
              -C'\eta P_1\le e_{Z_1}\le-k\eta P_1 .           \tag{6}
\]
In fact logits are $-\sum_j A_j z_{ji,*}+O(\|A\|^2)$
at each training input (using $i$ here for the input).
Thus their magnitudes are $O(S)$ on a late tail. The
hidden remainder is $O(\eta A_j S)$ from the logistic
change away from zero. In the readout, multiplying this
change by the gate displacement costs $O(\eta A_j S)$,
and the residual after subtracting its first-order part
times the endpoint activation costs $O(\eta h_j\|A\|^2)$.
For the sign use the
[normal logistic correction](MIXED-LOGISTIC-CORRECTION.md#3-a-strictly-signed-gain-at-the-ambiguous-gate).
Both readouts are negative, all input inner products are
positive, and $(1,0,1)$ is strictly active on both rays,
with endpoint activations $32h_1$ and $93h_2$. Its
contribution alone has magnitude at least $k\eta P_1$.

Let $Q_{i,n}=M_{i+n-1}\cdots M_i$ and $Q_{i,0}=I$.
For some $\beta=d+O(\eta^2)$,
\[
 \|Q_{i,n}^{-1}\|\le C'e^{\beta n},\qquad
 \|(Q_{i,n}^{-1})_{12}\|\le C' c n\eta e^{\beta n}.            \tag{7}
\]
For the first use
$x_{j,i}=Z_{j,i}/(\eta\tau_j A_{j,i})$ from the individual
estimates. The matrices $U_i=I-\eta\sum_j x_{j,i}J_j$
are $I+O(\eta)$ since the normalized coordinates are
bounded. Since $x_{j,i+1}-x_{j,i}=c_{j,i}+O(\eta)$,
\[
            U_{i+1}M_i U_i^{-1}=I+\eta G+O(\eta^2).
\]
The least singular value is at least $1-d-O(\eta^2)$ by
(4), giving the product bound. For the second, individual
inverse factors of this transformed product have off-diagonal
blocks $O(c\eta)$ by the row-diagonal change of coordinates
and comparison with zero coupling. Replace the factors by
their block diagonals one at a time. Their block diagonals
have operator norm no larger than the original factors,
so the telescoping sum proves (7) after undoing the
endpoint changes. The bound also holds for block $21$.

Set $r_i=P_{1,i}$. By (3) this quantity and each $R_{j,i}$
decay forward over $n$ steps by at least the rate
$\alpha=2d-O(\eta^2)>\beta$, meaning the later value is
at most $e^{-\alpha n}$ times the earlier one. Define
\[
   L_i=X_i+v_i,\qquad
   v_i=\sum_{n\ge0} Q_{i,n+1}^{-1} e_{i+n}.
\]
The series converges and $L_{i+1}=M_i L_i$ exactly,
since $M_i v_i=e_i+v_{i+1}$. Equations (6)–(7) give
\[
 \|v_i^{(1)}\|+c\|v_i^{(2)}\|
     \le C'(R_{1,i}+c R_{2,i})\le C'R_{1,i}.
\]
Here both $\eta\sum e^{-(\alpha-\beta)n}$ and
$\eta^2\sum(n+1)e^{-(\alpha-\beta)n}$ are bounded since
$\alpha-\beta\asymp\eta$.

The first normal of this correction satisfies
\[
 (v_i)_{Z_1}
   =\sum_{k\ge i}(e_k)_{Z_1}
                 -\eta\tau_1\sum_{k\ge i}c_{1,k}(v_k)_{A_1}.
\]
Take $i$ at an aligned pair start. By
[the opposite pairs](MIXED-QUADRATIC-APPROACH.md#1-estimates-along-each-trajectory)
the coefficients $c_{1,k}$ cancel in each pair.
Also $\left|(v_{k+1}-v_k)_{A_1}\right|\le C'\eta R_{1,k}$
by the correction equation and the preceding bounds.
Thus the second sum including its prefactor is
$O(\eta R_{1,i})$. The first sum is negative with
magnitude comparable to $P_{1,i}$ by (6) and the two-sided
ratio estimates (3). Using (5) with (1) gives, for $K$
sufficiently large and then $\eta$ sufficiently small,
\[
               -C' P_{1,i}\le(v_i)_{Z_1}\le-k P_{1,i}.         \tag{8}
\]
Only the product estimates enter this conclusion. Endpoints
can be chosen separately for this pointwise step.

## 4. Measuring contacts with the first row's own scale

We need the following refinement of the
[quadratic approach count](MIXED-QUADRATIC-APPROACH.md#3-comparing-different-first-words).
It applies without (1). Almost surely among the pairs
under consideration, the aligned pair starts satisfying
\[
                       |Z_{1,i}|\le M\eta P_{1,i}               \tag{9}
\]
have positive upper density, for one sufficiently large
constant $M$ independent of the heights. In fact the same
count gives a positive lower density. The use of $P_1$
here matters when the first readout or heights are small.

To prove the comparison estimate, use the same reference
ball and paired extensions as in that count. The errors
for two inputs with the **same** incoming first sign
are unchanged. At the **same** input compare opposite
first signs after reflecting the first normal, with
the second signs held fixed. Over each single step
conjugate by the same reflection, changing the prescribed
first sign at both steps. The constant half-gradient
part agrees exactly by reflection of its transverse jump
and invariance of the central vector. This includes the
linear readout change from the constant half-gradient.
The first-row active gate values on the two extensions
differ by at most $C'|Z_1|$ (at the tie each is either
zero or a multiple of $Z_1$). The logits therefore differ
by at most $C'A_1|Z_1|$ and each is $O(S)$.

In the remaining logistic part the readout discrepancies
are bounded by
\[
 C'\eta\big(|Z_1| S+(h_1+h_2)A_1 |Z_1|\big)
                    \le C'\eta^2 P_1
\]
using (3), (5) and a reset making the gate magnitudes
at most $C'h_j$ for each row. The first hidden discrepancy
is at most $C'\eta A_1 S$ by bounding the two remainders
separately. The second is $O(\eta A_2 A_1 |Z_1|)$,
at most $C'\eta^2 P_1$ on a late tail. For the two-step
comparison insert the actual intermediate state in the
second prescribed extension and use its bounded Lipschitz
constant on the first-step discrepancy. Estimate the second
discrepancy at that actual intermediate state. Both
single-step comparisons use the incoming orientation of
the pair. Taking absolute values only at the end preserves
the estimate. Thus the new opposite-orientation error is
$O(\eta P_1)$ in all coordinates, including the normal.

In [the slice proof](MIXED-QUADRATIC-APPROACH.md#4-encoding-only-unusually-close-approaches)
replace $H_l$ by the larger of the two values of $P_1$
at the start of pair $l$. These values decrease by (3).
A first differing sign with both symbols blank now costs
at least $M\eta H_l$ in signed normal difference by (9).
Up to that time the signed comparison is unchanged. Hence
the weighted maximum calculation in (7)–(9) there gives
exactly the same diameter bound on the initial $D$-plane.
The endpoint heights used to define a blank are those of
each individual trajectory. This is a Borel partition on
the convergence event, and the diameter calculation only
uses the first-disagreement inequality, with no requirement
that the two endpoints agree.

For clarity, the second word still costs at most
$\exp(2N(5/4)p)$ up to a polynomial on the countable
localizations for $N$ pairs, with $p=d+O(\eta^2)$.
The squared diameter contributes at most a constant times
$\exp((-4d+O(\eta^2))N)$ even discarding the extra inverse
expansion. Encoding at most $\delta N$ marked pair starts
costs at most $(N+1)\exp(N\delta\log(2e/\delta))$.
Choose $\delta>0$ of order $\eta/\log(1/\eta)$ with
sufficiently small constant. The area bounds are summable.
The [same countable localization and slice integration](MIXED-QUADRATIC-APPROACH.md#5-area-count)
therefore give the claim for pair starts. Density among
all physical times loses at most a factor of two.

## 5. Conclusion

At every sufficiently late mark (9), (8) gives
\[
           (k/2) P_{1,i}\le |(L_i)_{Z_1}|\le C' P_{1,i}
\]
by decreasing the step bound after fixing $M$. The
distance to the first-normal hyperplane is exactly this
absolute value. The finite family of actual endpoint
matrices, (7) and the faster decay of $P_{1,i}$ satisfy
§1. The upper density must be zero. This contradicts §4
off a null set and proves the theorem.

This reasoning first obtains a statement for almost all
trajectories by the two-dimensional slice estimate, then
applies a pointwise linear obstruction. It never assigns
a probability density to the endpoints. At small $h_2$
the term $\eta h_1\|A\|^2$ in the bound on the transported
readout correction can be comparable to or larger than
$P_1$, so (8) needs more work there.

## 6. Verification

Independent AI review checked the density argument, the
inverse-product rate and the comparison of opposite
orientations. Run `python -B verify_o8_linear_trajectory.py`.
The replay checks both logistic signs, 140 coordinate
changes, 16 exact steps of a truncated inverse series
and 36 mode comparisons including very small heights.
The inhomogeneities in the finite series are prescribed.
The replay tests the algebra and does not establish
realization or the infinite-time theorem by simulation.
