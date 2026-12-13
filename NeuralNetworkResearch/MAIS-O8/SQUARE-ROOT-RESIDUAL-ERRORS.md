# O8 — square-root residual errors and the number of persistent readouts

Use the notation and hypotheses of
[the summable-error proof](SUMMABLE-RESIDUAL-PERTURBATIONS.md)
(S below), except for its summability assumption. Write
\[
    D_k=\sum_i(\sqrt{\beta_{i,k}}-\sqrt{\beta^\circ_{i,k}})^2 .
\]

**Theorem 1.** The historical estimate (1) of S holds if
$\sum D_k<\infty$. In addition if $\sum Z^0_k<\infty$
then $\sum a_k^2 R_k^2<\infty$ and
$\sum(\Delta a_k)^2<\infty$. All step restrictions
depend only on the fixed data.

Since $D\le \sum_i|\beta_i-\beta_i^\circ|=d$, this
includes S. We record the changes carefully since a
bound proportional to $\sqrt D$ would not suffice.

## 1. Absorbing the square-root error

We have $d\le2\sqrt D$ by Cauchy–Schwarz and
$\sum\beta_i,\sum\beta_i^\circ\le1$. Reset to $d\le\eta$.
Use the new charge $Z=Z^0+(1+X)D$. In the large
segments of S, the sole use of a term *linear* in $d$
is the extra signed rise from matching high gates.
Here use
\[
            \beta_i\le2\beta_i^\circ+
                     2(\sqrt{\beta_i}-\sqrt{\beta_i^\circ})^2 .
\]
Thus when $A z_i>2|l_i|$ on a matching active input,
the sum of the corresponding $\beta_i z_i$ is at most
$8/M+2B\sqrt X D\le8/M+4B X D/M$. This gives the
same large-amplitude charge with adjusted fixed constants.
The lower bounds at wrong gates and suppression of large
matching gates on high wrong stretches still use
$d\le\eta$ as in S.

For the potential $V$ and $K,\mu,H,\lambda$ of
[the original estimate](FORCED-REVERSAL-BUDGET.md#4-bounded-readouts-with-arbitrary-partner-size),
let $e=B\sqrt X d$ so $e^2\le4B^2 X D$.
In the fixed-penalty envelope computation in S, the
total center and hidden-gain errors after multiplication
by $K/\eta$ are at most
\[
    K(|g|+e)e+
    C K(1+H/2)A R(|g|+e)/\sqrt\lambda+
    C K\eta H^2 A^2 R^2+
    K\lambda\eta g^2/2 .
\]
Here the $K/\eta$ factor is for changes of the envelope
after dividing the potential difference by $\eta^2$.
For fixed $H,K$ bound the first term by $g^2/16+C_K e^2$
and the mixed term by
$g^2/16+C_{K,H} e^2+C_{K,H}A^2 R^2/\lambda$ by Young.
Take the fixed $\lambda$ large enough and then $\eta$
small so the total is at most $g^2/4+B^2 A^2 R^2+C_{K,H}e^2$.
All new $e^2$ terms are absorbed in $C' Z$. Thus the
same one-step inequality (13) holds. The complete-block
proof needed only $d\le\eta$ beyond that inequality,
the reference variation and the actual weighted logit
charge. The latter two are still in $Z^0$. This proves
the estimates up to the final summation in S.
Here the fixed envelope parameters still precede the
small-step choice.

The last absorption in S now uses
$C\eta^2\sum^{\rm tail}D<1/2$, proving the historical
bound. If $\sum Z^0<\infty$, then $X$ is bounded
and $\sum Z<\infty$. In the fixed-penalty version of
F (26), where F denotes the original estimate, the
potential has a uniform lower bound because
$P\le BH\|u\|$. Along post-reversal horizons absorb
the $C\eta\sum(\Delta a)^2$ term. This leaves a finite
sum of $(\Delta a)^2$, hence $\sum Q<\infty$.
By F (9) there are only finitely many marked runs
reaching $H$. Indeed a run above $M_0$ either ends
or persists. If the latter and reversals persist, the
readout jumps at crossings would contradict this square
sum. Thus eventually $A\le H$. On the resulting tail
sum F (17) over consecutive complete blocks. The terminal
remainder, if present, has $\sum R$ at most the block
cutoff and hence bounded $\sum A^2R^2$. Telescoping
the bounded-below potential now gives
$\sum A^2 R^2<\infty$ as claimed.

## 2. A criterion on the other rows

Use the actual positive-diversity dynamics at any
finite width and sufficiently small fixed step, off
finite-time null events. Say a live row is negligible
for this argument if
\[
                         \sum_k a_{j,k}^2 R_{j,k}<\infty,      \tag{2}
\]
where $R_j$ is the actual active residual mass before
the step factor. This includes square-summable readouts.
A row satisfying (2) has bounded parameters. Indeed
$\sum\|\Delta u_j\|^2\le B^2\eta^2\sum a_j^2 R_j$
is finite. The imbalance is bounded above by its initial
value plus this sum, and below by the minimum of zero
and its initial value. If the row reverses infinitely,
the post-reversal estimates and excursion bound of
F §5 prove boundedness. If its sign stabilizes, an
unbounded row would enter its cone and satisfy
$|a_j|\ge t_j/2\to\infty$. Then (2) would imply
$\sum |a_j|R_j<\infty$ on the tail, contradicting
$t_j\to\infty$. Conversely every bounded eventual-sign
row satisfies (2) by the signed separator comparison.

Omit any collection of rows satisfying (2) when forming
the reference logits, retaining their influence on the
**actual** step. Their combined logit $b_i$ is bounded.
The log residual is 1-Lipschitz, so
\[
 (\sqrt{\beta_i}-\sqrt{\beta_i^\circ})^2
                 \le C_{\rm path}\beta_i b_i^2.
\]
For this inequality apply the mean value bound to the
exponential of half the log ratio, which is bounded
on the given trajectory. Squaring the finite logit
sum and using bounded hidden vectors gives
$\sum_k D_k\le C_{\rm path}\sum_{j\ {\rm omitted},k}a_{j,k}^2 R_{j,k}<\infty$.
The path constant affects only the reset and initial
bound.

## 3. Consequences on the original trajectories

**Theorem 2.** Fix positive diversity, finite width
and sufficiently small fixed step. Suppose at most one
infinitely reversing readout fails (2). Then, up to
the finite-time and bounded-companion null events:

* On an unbounded trajectory the strict verdict equals,
  eventually, positivity of the frozen probe sum together
  with absence of any negative permanent test. A negative
  unbounded fixed-sign row forces probe divergence to
  minus infinity.
* On a bounded trajectory every surviving readout has
  finite square sum. All parameters converge, all live
  readouts tend to zero, and the probe tends to the
  frozen sum. In particular the case of **exactly one**
  reversing readout failing (2) cannot occur on a
  bounded path.

To prove this, remove dead rows. Let $V$ be the unbounded
rows of eventual fixed sign. The bounded fixed-sign rows
and all reversing rows except for the possible exception
can be omitted by §2. If the exception exists, use the
logits of $V$ as reference outside logits for that row.
Theorem 1 and the separate row charges in
[the one-row comparison](ONE-REMAINING-ROW.md#1-a-size-comparison-that-does-not-pool-the-residuals-first)
give
\[
               \max_{i\le k} X_i
                      \le C_{\rm init}+C\eta\sum_{j\in V} t_{j,k}^2 .
\]
If $V$ is empty the right hand side is bounded and
$Z^0=0$. All rows are then bounded and every live row
has active mass bounded away from zero, so Theorem 1's
square sum implies (2) even for the exception.
The same boundedness and square sums are immediate when
there is neither an exception nor a member of $V$.

On any bounded trajectory under the hypotheses,
$\sum a_j^2<\infty$ for every survivor and the imbalance
identity gives $\sum(\Delta a_j)^2<\infty$.
Use [the endpoint argument](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
after removing the dead rows. It gives convergence and
the stated probe limit. When the frozen sum is zero,
this alone does not decide the strict verdict.

On the unbounded event $V$ is nonempty. Every row
outside $V$ other than the exception is bounded.
Consequently (2) of the one-row comparison holds with
the entire outside group, and its §§2–4 prove the
unbounded assertion. In the common-sign case the
excursion bound is needed only for the single possible
unbounded reversing row. The remaining bounded rows may
interact and reverse arbitrarily as allowed by
[the bounded-companion theorem](INTERACTING-BOUNDED-SURVIVORS.md).
The equivalence with the test formulation follows
as in [the permanent-test reduction](UNCOVERED-ERROR-COUNT.md#2-why-the-locked-scale-must-reach-logarithmic-size).

In particular, failure of strict stabilization on an
**unbounded** trajectory requires at least two infinitely
reversing readouts with divergent sums in (2), up to
a null set. Failure of parameter convergence on a
**bounded** trajectory has the same necessary condition.
These statements concern different observables when
the limiting probe is exactly zero.
