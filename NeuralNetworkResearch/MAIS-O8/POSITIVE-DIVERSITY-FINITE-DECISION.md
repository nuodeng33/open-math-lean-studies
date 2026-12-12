# O8 — almost-sure finite decisions at positive diversity

**Theorem.** In the original width-one model take one of the
following parameter ranges and any $\sigma>0$. For each fixed
$L,\varepsilon$ use a sufficiently small **fixed** step.

| Length | Positive diversity |
|---|---|
| 4 | $0<\varepsilon<28/55$ |
| 5 | $0<\varepsilon<110/239$ |
| 6 | $0<\varepsilon<16/37$ |

Every real diversity in these ranges is included, in particular
$1/50$ and $1/5$ at all three lengths. With absolutely continuous
initialization almost surely the unit either dies in finite time
or passes the [permanent activity test](FINITE-ACTIVITY-TESTS.md)
in finite time. A survivor is unbounded, and the limiting strict
probe indicator on it is zero. Consequently for the prescribed
Gaussian law,
\[
  \bar q_\varepsilon(1,\sigma,L,\eta)
   =\sum_{j\ge0}\Pr(\text{first death at }j,\ f_j(X)>0).
\]
For computable inputs under these hypotheses the limit is computable
to **arbitrary absolute accuracy** by two-sided enclosure. This gives
termination without an a priori rate or an explicit step threshold.
Unlike the previous first-death formula alone, the computation
bounds the unexamined tail using both absorbing decisions.

## 1. Excluding all bounded survivors

For one survivor with infinitely many sign changes use
[the endpoint theorem](REVERSAL-ENDPOINTS.md) and
[alternation](ALTERNATION-AND-NULL-FAST-LIMITS.md).
Its hidden limit is balanced with at least one strict active
input. For a bounded survivor with eventual strict sign use
[separator summability](PROBE-TIES-ALL-LENGTHS.md#3-consequence-for-one-neuron)
for convergence, zero readout limit and balance. In either case a
fixed final mask is null, so a training gate must recur. For the
eventual-sign case the [origin](ALL-DIVERSITY-ORIGIN-MASKS.md)
and [supporting faces](BOUNDED-OFFSETS-AND-DIAGONAL.md)
are excluded, so the strict set is again nonempty.

The extra work here is to include even the directions at which
the limiting probe is strictly **negative**. Consider first a
single training tie. Every sector has nonzero transverse gradient
by the all-sector check of [the period-two proof](PERIOD-TWO-EXCLUSION.md).
When the two projections have the same strict sign, the tied
gate is eventually monotone for a fixed-sign survivor. For
infinite reversals the same-sign arguments of the period-two and
[near-critical](LENGTH-FOUR-NEAR-CRITICAL.md) proofs exclude the
basin. Those estimates apply to a single recurring gate before
any probe restriction.

Enumerating the weak opposite-slope sectors **without testing the
probe** gives only the following rows below the indicated cutoffs.
All are present for the whole corresponding range. Every tied
input has positive label. The column $k_0$ gives the off-gradient
oriented by $s=-1$ in units of $\varepsilon/(2L^2)$.

| $L$ | Tied $(p,c)$ | Ray | $k_0$ | $\alpha$ |
|---|---|---|---|---|
| 4 | $(0,3)$ | $(33,-3,-11)$ | $(1,11,0)$ | $1/10$ |
| 5 | $(0,3)$ | $(48,-5,-16)$ | $(2,16,1)$ | $1/2$ |
| 5 | $(2,4)$ | $(118,-9,-25)$ | $(0,25,-9)$ | $2/3$ |
| 6 | $(0,3)$ | $(66,-7,-22)$ | $(3,22,2)$ | $9/10$ |
| 6 | $(1,4)$ | $(119,-11,-27)$ | $(1,28,-7)$ | $1/18$ |

These fractions are constant even for irrational diversity because
no top input is active or tied. Each ray has strictly positive
probe, so the existing [length-four argument](LENGTH-FOUR-SELECTION.md)
and [two-length reduction](L56-SELECTION-REDUCTION.md) already
exclude infinite reversals there. With eventual sign only $s=-1$
can give a recurrent positive-label tie by the finite potential.
The [rational](RATIONAL-SWITCH-RETURN.md), [symmetric](SYMMETRIC-SWITCH-RETURN.md)
and [central odd](ODD-SWITCH-RETURN.md) arguments apply.
The odd row has $k/h<1/2$ by direct projection of its $k_0$.

For multiple ties the isolated balanced rays below the cutoffs
number 9, 19 and 44 respectively. All except $(L,\varepsilon,u_*)=
(6,6/19,(-4,1,0))$ up to scale have nonnegative limiting probe.
The previous nonnegative-probe proofs exclude reversals on those
rays up to null sets. The separate [five-tie proof](L6-SIX-NINETEENTHS.md)
excludes the one negative-probe ray listed above. Every tied projection
is strictly positive for **every** mask on all these isolated rays
by direct summation. A fixed sign thus makes each gate eventually
monotone, excluding recurrence.

The persistent rays are exactly $(16,-1,-4)$ at length four,
$(9,-1,-4)$ at lengths five and six, and $(10,-1,-3)$ at length
five. They have nonnegative limiting probe, so again infinite
reversals are excluded. For eventual sign, [the persistent
classification](PERSISTENT-CLASSIFICATION.md) leaves only
$(10,-1,-3)$, orientation $s=-1$, with its negative-label
tie eventually off. In the [corresponding table](L56-PERSISTENT-RAYS.md)
the remaining two slopes are 11 and 0, and the two gradients
are independent. Apply [the zero-on-slope proof](ODD-SWITCH-RETURN.md#6-zero-slopes-and-the-probability-consequence).

This excludes all bounded never-dead trajectories outside a null
set. The reversal endpoint theorem makes every unbounded trajectory
eventually sign-stable, hence it passes the permanent activity test.
The result follows from the two absorbing verdicts in that proof.

## 2. Finite computation

At any positive diversity and $\eta\le1/(512(2L+1)^3)$ an open
box of standardized initializations can certify either of two
results. At training death return the sign verdict of the frozen
probe, and at permanent activity return zero. If a finite step
has unresolved mask signs, leave the box undecided. These are
tests for the asymptotic verdict, not for the current prediction.
Off the null sets of finite-time boundaries, the actual finite
certificate has strict margins.

The [implementation](o8_positive_decision.py) for rational parameters
uses the rational outward-rounded interval, Gaussian mass and
logistic routines of [the zero-diversity replay](verify_o8_selection.py)
with a separate positive-diversity update. It sums disjoint lower
box masses for positive and zero verdicts. If their totals are
$A_N,B_N$, then $[A_N,1-B_N]$ contains the entire range between
the liminf and limsup, by dominated convergence on each certified
event. Intersect these intervals as levels increase.

At level $N$ take $[-N,N]^4$, mesh $2^{-N}$, horizon $N$ and
precision $64+16N$ bits. At almost every point in §1's regime,
some **fixed finite** time certifies the decision. The interval
calculation on that point's boxes converges through that time as
$N$ increases, so all sufficiently fine boxes containing it are
decided. Thus the total undecided Gaussian mass tends to zero.
For precision, the Taylor remainder of the Gaussian integral in
the imported CDF routine is at most $2^{-72-16N}$ before its
normalizing factor. Its partial sums at the stopping index are
bounded by the integral plus that remainder. The enclosing
normalizer and the final downward rounding cost $O(2^{-64-16N})$
absolute mass per coordinate interval. Even summing over the
$O(N^4 2^{4N})$ boxes, the total undercount tends to zero. Thus
any requested tolerance is achieved after finitely many levels.
Computable real parameters can similarly be supplied by refining
rational enclosures. Only comparison of the rational probability
interval width with the tolerance is needed for stopping.

For a finite run the returned interval is valid even if it is
wider than requested. The function `enclose` with no level cap
implements the promised terminating procedure. This is an
existence and computability result. Grid growth is prohibitive at
high precision, and the sufficient small-step hypotheses for
termination have not been made numerical here.

## 3. A positive first-update contribution

Besides the mass of initially dead units there is always a strictly
positive width-one contribution from death after the first update.
Use standardized coordinates $(a,u_0,u_1,z)$ with
$z=u_0+Lu_1+u_2$ and
\[
   1<a<2,\quad 0<u_0<1/4,\quad 1/L<u_1<5/(4L),
                     \quad 0<z<\eta\varepsilon/4 .
\]
The actual initialization is multiplied by $\sigma$. The only
active gate is $x=(1,L,1)$, a wrong input. Its residual is at
least $\varepsilon/(2L^2)$ because the logit is positive.
The new gate in standardized units is
$z-\eta a\beta\|x\|^2<0$ and all other gates decrease. The readout
remains positive since its loss is at most $\eta z$. The probe
starts above $1/2$ and loses at most $2\eta(1+hL)$, $h=\lceil
L/2\rceil$, less than $1/2$. These inequalities use only the
explicit cone step bound. The coordinate transformation has
Jacobian magnitude one, and the squared standardized norm is
less than seven. Hence the four-dimensional standard Gaussian
density exceeds $1/4096$ there and the extra mass is at least
$\eta\varepsilon/(64L\cdot4096)$.

With $D,D_0$ the dead and jointly dead probabilities from
[the spherical calculation](ZERO-DIVERSITY-FINITE-DECISION.md),
the analytic initialization bracket in the code therefore uses
\[
 \frac{D-D_0}{2}+\frac{\eta\varepsilon}{64L\cdot4096}
 \ \le\ \liminf_k q(k)\le\limsup_k q(k)
 \ \le\ 1-\frac{D+D_0}{2}-0.01322993-0.00991319.
\]
The last two terms use the disjoint initial activity events
from [the permanent tests](FINITE-ACTIVITY-TESTS.md#4-the-initial-bracket-at-any-width).

## 4. Reproduction

Run the following with Python 3, assertions enabled.

~~~text
python -B verify_o8_positive_decision.py
python -B o8_positive_decision.py --replay
python -B o8_positive_decision.py --length 4 --diversity 1/50 --step 1/10000000 --max-levels 1
~~~

The first command checks the single-tie sectors and 104, 296 and
792 isolated mask/input projection comparisons. The second tests
live and first-update boxes at three lengths and one coarse
disjoint level. At length four and 2% diversity with step $10^{-7}$
the analytic bracket rounded outwards is $[0.013521,0.734659]$.
It is deliberately coarse. This numerical step meets the explicit
bracket condition. The calculation makes no claim that it meets
the additional sufficient step bounds for almost-sure termination.

Independent review found an integer-division issue in the preliminary
full-diversity API. The implementation now normalizes integer inputs
to fractions before division and rejects floating-point parameters.
The replay includes a narrow two-step regression at length five in
which rounding the weight $1/25$ used to change the verdict. This
fix does not change the theorem or the rational CLI examples.
