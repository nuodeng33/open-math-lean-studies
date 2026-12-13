# MAIS-O8 — finite-width selection

The [original problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md)
asks for the ordinary fixed-step probability limit and its value.
The [published v1](https://doi.org/10.5281/zenodo.25085779) is the
earlier partial result. The research below is subsequent to v1.
No new publication is claimed. The main question remains open.

## Current results and proof dependencies

See [the comparison of overlapping results](#relation-to-earlier-proofs) for the scope of the reversal estimates.

* **[Near collisions of readout curvatures](CURVATURE-NEAR-COLLISIONS.md)**
  and **[small positive overlap](SMALL-POSITIVE-OVERLAP.md)**.
  At width two and positive diversity, suppose the maximum
  training activation $P$ tends to infinity with bounded
  logits and $\|a\|=o(P)$ (automatic at $\eta<(2L+1)^{-2}$).
  Almost surely the two readout curvature eigenvalues come
  within $O(P)$ infinitely often while their scale is
  $P^2$. With both rows live there must also be arbitrarily
  late full-rank states with a shared input and one positive
  activation of size $O(P^{-3})$. These statements may use
  **different** vertices. See the [gap checks](verify_o8_curvature_gap.py)
  and [overlap checks](verify_o8_small_overlap.py).
  The remaining cases include transitions between these
  regimes, unbounded logits and returns to bounded activation.
* **[What large readouts require](RESIDUAL-WINDOWS-AT-LARGE-READOUTS.md).**
  At width two, positive diversity and $0<\eta<(2L+1)^{-2}$,
  bounded training logits force bounded readouts, including
  under cancellation. More generally, under the stated
  margin condition, unbounded readouts require arbitrarily
  long windows in residual time with arbitrarily small
  cumulative readout-weighted active mass. The proof covers
  nonvanishing steps in residual time.
* **[A uniform bound above a rank threshold](BOUNDED-PRODUCT-ABOVE-RANK-THRESHOLD.md).**
  At width two with bounded training logits, both rows live
  and any fixed step, $P\|a\|$ is uniformly bounded where
  the smaller singular value of the training activation
  matrix exceeds a fixed threshold. No normalization of
  that singular value is needed.
  [Finite checks](verify_o8_residual_windows.py) cover
  identities from both proofs.
* **[Loss oscillation on bounded-logit escape](LOSS-OSCILLATION-ON-ESCAPE.md).**
  At width two, positive diversity and $0<\eta<(2L+1)^{-2}$,
  almost surely a largest training activation tending to
  infinity with bounded logits requires loss oscillation of
  a fixed positive size for each logit bound. There must
  also be arbitrarily late full-rank vertices with both
  positive and negative margins bounded away from zero.
  The result allows cancellation between rows.
  At any finite width and step with bounded
  logits, [a positive fraction of readout energy](ENERGY-NEAR-RANK-DEFICIENCY.md)
  on unbounded trajectories occurs below a fixed threshold
  for the least singular value of the activation matrix.
  [Finite checks](verify_o8_rank_energy.py) cover the scaled
  identities, endpoints and logit pairing.
* **[Divergent maximum training activation at width two](MOVING-READOUT-DIRECTION.md).**
  At positive diversity and any fixed step, almost surely
  $P_n\to\infty$ implies $\limsup P_n\|a_n\|=\infty$, where
  $P_n$ is the largest training activation over both rows.
  This covers changing masks and changes of the leading row.
  Under a bounded product the proof first establishes
  [convergence of the training logits](DIVERGENT-SCALE-LOGITS.md)
  and [loss of full rank after normalization](FULL-RANK-PASSAGES.md)
  at any fixed finite width. The probability argument tracks
  a moving readout direction when only one singular value
  remains large.
* **[Unequal activation scales](CLIPPED-SECANT-CURVATURE.md).**
  At width two with positive diversity and any fixed step,
  write $P=Z_l$ for the maximum training activation of a row
  with infinitely many readout reversals. Almost surely one
  cannot have $P\to\infty$, $|a_l|+|a_j|+Z_j=O(P^{1-\sigma})$
  and $|a_j|Z_j\le C+h\log P$ on a tail with $3h/2<\sigma\le1$,
  $h\ge0$. A bounded one-sided partner output improves the
  condition to $h<\sigma$. The underlying
  [comparison of two trajectories](SECANT-EXPANSION.md)
  also gives a weighted curvature test and a finite-length
  estimate with arbitrary changes of activation mask.
* **[Width two before the first test or death](WIDTH-TWO-FIRST-EVENT.md).**
  At lengths 4–8 for every positive diversity, and for other
  lengths outside the stated finite exceptional lists, existence
  at sufficiently small fixed steps is equivalent to convergence
  of the single finite-time probability of a positive probe
  **before either row dies or passes a permanent test**.
  The constant term includes a possible bounded one-row term
  which vanishes in the stated rational cases. The outstanding
  probability has no proved tail rate.
* **[A necessary two-row obstruction at any finite width](TWO-INFINITE-MOVEMENTS.md).**
  At positive diversity and sufficiently small fixed steps,
  failure of eventual strict probe selection on an unbounded
  path requires at least two rows that each reverse infinitely
  often and have divergent squared hidden movement, up to a
  null set. On bounded paths, absence of such a pair gives
  full parameter convergence but still leaves a zero probe
  limit to analyze. The [absolute](SUMMABLE-RESIDUAL-PERTURBATIONS.md)
  and [square-root](SQUARE-ROOT-RESIDUAL-ERRORS.md) perturbation
  estimates keep the error in the actual vertex residuals.
  [Exact checks](verify_o8_residual_perturbations.py) cover the
  envelope, logistic comparisons and movement bounds.
* **[A count of strict errors outside the tested rows](UNCOVERED-ERROR-COUNT.md).**
  At any fixed width, positive diversity and sufficiently small
  fixed steps, with at least one permanently tested row and
  at most two other untested survivors, a small enough multiple
  of $\eta^{-2}\log\log n$ errors on inputs outside all tested
  rows suffices for eventual selection. Errors touching the
  tested rows are unrestricted. A signed series of finite-time
  probabilities isolates the remaining contribution to the
  ordinary limit. [Finite checks](verify_o8_error_count.py)
  cover changes of sign of the frozen sum and the error charges.
* **[One remaining row at arbitrary width](ONE-REMAINING-ROW.md).**
  At positive diversity and sufficiently small fixed steps,
  once there is a permanently live locked row and at most
  one other live row outside the cones on a tail, the
  probe verdict stabilizes almost surely. This allows
  arbitrarily many training mistakes. A [forcing bound](OUTSIDE-LOGIT-FORCING.md)
  charges an infinitely reversing row only to the outside
  logits and their variation. [Rational tests](verify_o8_outside_logit_forcing.py)
  check separate row charges, offset windows and gate transfers.
* **[Eventual nonnegative training margins](NONNEGATIVE-TRAINING-PROBE.md).**
  At widths one through three and sufficiently small fixed
  steps, positive diversity, even arbitrarily changing
  training ties are allowed. Almost surely on this event,
  either all rows freeze or $f_k(X_*)=-\Theta(\log k)$.
  The [finite checks](verify_o8_nonnegative_probe.py)
  cover activation inclusion, deactivation and the
  squared-height estimate. The remaining probability
  contribution comes from recurrent strict errors.
* **[Strict accuracy already determines the width-three probe](STRICT-ACCURACY-PROBE.md).**
  With positive diversity and sufficiently small fixed steps,
  eventual strict training accuracy forces unbounded rows of
  both signs and $f_k(X_*)=-\Theta(\log k)$ off finite readout
  zeros. The same conclusion holds at any finite width with
  at most two live rows outside the locked cones after reset.
  The [coverage proof](SUBLINEAR-OFFSET-COVER.md) allows growing
  offsets. [Exact checks](verify_o8_strict_probe.py) test the
  two grid orientations, corner inequalities and probe deficit.
  The recurrent-error event is still open.
* **[Eventual strict accuracy at width two](WIDTH-TWO-STRICT-ACCURACY.md).**
  At positive diversity and $0<\eta\le1/(4(2L+1)^3)$,
  eventual strict training accuracy is equivalent to vanishing
  loss and escape. No uniform margin is required.
  At [width three](WIDTH-THREE-MARGIN-SPLIT.md), for sufficiently
  small fixed steps off finite readout zeros, even an eventual
  lower bound $c/k$ on the minimum margin gives escape.
  A strictly correct tail without escape would have both
  near-zero and logarithmic margins on a set of iterations
  of density one. [Exact checks](verify_o8_strict_accuracy.py)
  test bounded-row growth and the retained-row mass estimate.
  How often these conditions occur remains open.
* **[Vanishing loss with at most three unbounded rows](THREE-REVERSER-ESCAPE.md).**
  At arbitrary fixed step and positive diversity, off finite
  readout zeros, vanishing training loss implies escape when
  at most three rows are unbounded. This includes width three
  without any reversal hypothesis. The [narrow-band comparison](NARROW-READOUT-BANDS.md)
  allows arbitrarily large hidden vectors relative to the readout.
  [Rational checks](verify_o8_narrow_readout_bands.py) cover
  interpolation, exclusive motion and both partition budgets.
  The probability of loss decay is still unknown.
* **[Loss decay with at most two unbounded reversing rows](TWO-REVERSER-ESCAPE.md).**
  At any finite width and any fixed positive step, for
  positive diversity off finite-time readout zeros, if loss
  tends to zero and at most two unbounded rows change sign
  infinitely often, then all unbounded rows eventually lock,
  the full direction converges and the probe tends to minus
  infinity. A [squared residual test](SQUARED-RESIDUAL-ESCAPE.md)
  gives another sufficient condition without a reversal count.
  [Exact local checks](verify_o8_two_reverser_escape.py)
  cover cone steps, orientation switches and excursion inequalities.
  Neither hypothesis is automatic for arbitrary initializations.
* **[All positive diversities at lengths seven and eight](L78-SELECTION.md).**
  At width one and sufficiently small fixed steps, the
  ordinary limit exists. For every rational diversity only
  positive-probe first deaths contribute. The [suffix-middle
  proof](SUFFIX-MIDDLES.md) addresses 32 directions left
  by the general sieve. The stronger two-sided computation
  still has separate conditions.
* **[Entry at four times the logarithm of the norm](FOUR-LOG-ENTRY.md).**
  At positive diversity, arbitrary finite width and any
  fixed positive step, it suffices to reach
  $\min_i y_i f(x_i)\ge4\log N-\log\log N+C_0$
  at sufficiently large norm $N$. The block endpoints
  are median occurrences of frequent joint masks. This
  improves the coefficient six in the earlier comparison.
  The constants and the probability of entry remain open.
* **[Six times the logarithm of the norm](SIX-LOG-ENTRY.md).**
  For positive diversity, any fixed step and any finite
  width, it suffices that every signed training logit be
  at least $6\log N$ at one sufficiently large norm $N$.
  Then the full direction and normalized margin converge,
  and the limit of the probe logit divided by $\log k$ is
  at most $-h/(h+1)$, $h=\lceil L/2\rceil$. This uses
  [a relative hidden gain](RELATIVE-HIDDEN-GAIN.md) to
  reduce the previous coefficient 32. Entry from arbitrary
  initializations remains open.
* **[Full direction after escape](DIRECTION-CONVERGENCE.md).**
  Under any of these logarithmic entry criteria, the entire parameter
  vector divided by its norm converges. The proof gives
  an algebraic bound on the margin deficit and an
  $O((\log\log k)^{-1/(3m+4)})$ directional error bound.
  It allows changes of training masks throughout.
* **[Logarithmic entry at any finite width and step](LOGARITHMIC-MARGIN-ENTRY.md).**
  If all training margins reach $32\log N$ together at
  a sufficiently large parameter norm $N$, then the
  [normalized minimum tends to a positive level](POSITIVE-MARGIN-LEVELS.md)
  and the minimum raw training margin is
  $\log k+\log\log k+O(1)$. A [two-row cover of each label](DIAGONAL-COVER-MARGIN.md)
  gives a width-independent lower bound $\sqrt3/8$ on the
  limiting level and a strictly negative normalized probe.
  The norm threshold is not evaluated.
* **[A positive normalized margin at large norm](POSITIVE-MARGIN-ESCAPE.md).**
  At any finite width and any fixed step, for each
  $\delta>0$ one sufficiently large state with every
  training margin at least $\delta\|\Theta\|^2$ forces
  divergence with square-summable motion and probe
  logit tending to minus infinity. This is a sufficient
  condition. The size threshold is not numerical.
* **[Finite exceptional sets at width one](FINITE-EXCEPTION-SELECTION.md).**
  At every integer $L\ge4$, the ordinary
  selection limit exists at sufficiently small fixed
  steps outside a finite list of rational diversities.
  For rational diversity outside a second finite list
  the first-death probability is computable to arbitrary
  accuracy, under the same type of step promise. There is
  also an explicit open interval at zero for real diversity.
  [Short windows](PERSISTENT-SHORT-WINDOWS.md) cover the
  four remaining persistent cases. The [angular sweep](ANGULAR-LISTS.md)
  checks the two-sided computation criterion for 2% and
  20% at every length from 7 through 17, extending the
  earlier results at lengths 4–6. No numerical threshold
  or general algorithm for irrational slopes is claimed.
* At zero diversity the [finite-decision argument](ZERO-DIVERSITY-FINITE-DECISION.md)
  covers arbitrary widths and positive steps, with an almost-sure
  terminating decision and a probability approximation procedure.
* For positive diversity the [one-live estimates](REVERSAL-ENDPOINTS.md)
  prove convergence to a finite balanced endpoint under infinitely
  many readout reversals at sufficiently small fixed steps.
  [Effective blocks](EFFECTIVE-REVERSAL-BLOCKS.md) and the
  [curvature estimates](REVERSAL-CURVATURE-WINDOW.md) make sufficient
  steps constructive. The constants are very conservative.
* [Almost-sure alternation](ALTERNATION-AND-NULL-FAST-LIMITS.md)
  gives the remaining sign pattern, parity limits and a Cesàro limit
  under the finite probe-ray test. For all lengths on the
  eventual-sign event, [the probe-tie argument](PROBE-TIES-ALL-LENGTHS.md)
  covers exact zero limiting probe gates. It uses
  [the origin mask theorem](ALL-DIVERSITY-ORIGIN-MASKS.md),
  [the face enumeration](BOUNDED-OFFSETS-AND-DIAGONAL.md) and
  [the tilted barrier](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md).
* **Ordinary positive-diversity limit for one neuron.** At length
  four, [the combined proof](LENGTH-FOUR-SELECTION.md) covers
  **every** $0<\varepsilon\le1$ for sufficiently small fixed step
  depending on the diversity and any positive Gaussian scale.
  The [uniform step certificate](LENGTH-FOUR-UNIFORM-STEP.md)
  works on every closed positive-diversity interval. The sufficient
  bounds are extremely conservative.
  The answer is the sum of the positive-probe first-death
  probabilities. No limit in the step parameter is taken. The
  formula has no proved effective upper tail bound here. The proof
  includes the [positive multiple ties](POSITIVE-MULTIPLE-TIES.md),
  [mixed triple tie](MIXED-FOUR-ELEVENTHS.md), and
  [neutral opposite slopes](NEUTRAL-OPPOSITE-SLOPES.md).
  It leaves open whether all readout reversals cease at diversities
  where a reversing limit could have strictly negative probe gate.
* **Lengths five and six, width one.** The [selection proof](L56-SELECTION-REDUCTION.md)
  covers every positive diversity and Gaussian scale at sufficiently
  small fixed steps depending on the data. It uses the
  [persistent classification](PERSISTENT-CLASSIFICATION.md),
  [weak word count](SCALAR-SWITCH-ENTROPY.md), and the eight
  remaining cases in [mixed fans](L56-MIXED-FANS.md),
  [six sevenths](L6-SIX-SEVENTHS.md) and [nine tenths](L6-NINE-TENTHS.md).
  At both 2% and 20% diversity only positive-probe first deaths
  contribute. At other diversities a bounded switching event may
  also contribute within the listed intervals.
* The [length-eleven top tie](L11-PERSISTENT-TOP.md)
  and the [mixed pair at lengths at least seventeen](PERSISTENT-MIXED-135.md)
  have null infinitely reversing basins at every positive
  diversity for sufficiently small fixed steps. Both
  use the actual signs on the exceptional masks.
* **[Rational switching without a ratio restriction](ODD-RETURN-WINDOWS.md).**
  For a bounded, eventually fixed-sign survivor with one
  recurring gate, a rational slope fraction suffices for
  nullity under the stated hypotheses, including at central
  odd denominators. The new weight estimate controls a
  backward departure following a backward reset. It also
  covers the window where the leading reset drift vanishes.
* **[Single limiting tie on a bounded positive-readout tail](SINGLE-SWITCH-SIZE.md).**
  At any length with nonnegative limiting probe and one
  tied training input the jump to transverse ratio is at
  most $1/2$ on a possible recurrent tail. At rational
  positive diversity this removes the corresponding bounded
  switching contribution for sufficiently small fixed steps.
* **[At most one recurrent gate at any length](ONE-RECURRENT-GATE.md).**
  At sufficiently small steps, infinite reversals with at
  most one infinitely switching training gate have null
  basin. This includes the parallel case, both zero-slope
  endpoints and all [opposite projections](OPPOSITE-PROJECTIONS.md)
  with no mutual inner-product restriction.
* **[The equal neutral one-gate case](NEUTRAL-RADIAL-BOUND.md).**
  With opposite slopes, equal gradient norms and neutral
  curvature, projection to the next side change rules out
  infinite recurrence at sufficiently small step. There is
  no sign assumption on the mutual product of the gradients
  or on the quadratic logistic correction.
* **[Mixed ties with signed projections at any length](TIED-MASK-POTENTIAL.md).**
  If every tied projection has the sign of its label on
  both extreme masks, the one-row basin of infinite readout
  reversals at this endpoint is null at sufficiently small
  fixed steps. The proof handles near-critical curvature
  and families with arbitrarily many ties. Together with
  [the persistent angle classification](PERSISTENT-CLASSIFICATION.md)
  this covers all persistent mixed rays with nonnegative
  probe at $L\ge39$: the largest surviving exceptional
  probe cutoff is $\lceil L/2\rceil\le135/7$.
* **[Surviving a large reversal](REVERSAL-CONE.md).**
  When $\|u\|\le\eta |a|\omega_*^2/64$, two more live
  updates force the largest wrong height to be
  $O(|a|/\eta+1/|a|)$ for $\eta\ge1$, except for a
  negative-to-positive reversal followed by a top contact
  at nonuniform weights. A complementary cone with small
  wrong height needs a contact at $c\ge6$ to avoid
  simultaneous gate decrease.
* **[Thin gates at every sufficiently large scale](RECORD-CONTACTS.md).**
  At $\eta\ge64B^2L/\omega_*$ a single surviving row almost
  surely reaches a correct gate of height $O(1/R)$ with
  readout at least $cR$ between its first hits of $R$ and
  $K R$, for every sufficiently large $R$. This finite
  comparison allows sign changes, including return overshoots.
  The probability of indefinitely repeated contacts is open.
* **[One survivor at any positive step](ONE-ROW-RECORDS.md).**
  Its historical maximum training height is at most a constant
  times one plus the initial maximum and the historical maximum
  readout magnitude. At $\eta>4\sqrt2/\omega_*$ every survivor
  almost surely has unbounded readout. At still larger steps
  survival requires infinite readout weight on steps with an
  active correct input of bounded margin. These statements
  leave the probability and verdict of survival open.
* **[Readout-only convergence under $\eta H^{20}\le c$](TWENTIETH-POWER-READOUT.md).**
  For two training rows, positive diversity and arbitrary
  switches, a readout cap $H$ alone gives an imbalance
  allowance $C\eta H^8$ under this improved condition.
  This uses a [cubic bound on the time lag](CUBIC-LAG.md)
  valid at any fixed finite width. There is still no uniform
  step for the union of all readout caps.
* **[A polynomial step condition with only a readout cap](POLYNOMIAL-READOUT.md).**
  At width two, every positive diversity and every length,
  $\eta H^{66}\le c$ gives convergence on a tail where the
  readout norm is at most $H$. No hidden scale, curvature,
  initial mask, subsequent signs or switch counts need to
  be prescribed. The bound controls motion on finite capped
  segments even if the readout later escapes. A bounded
  endpoint does not alone determine the strict probe verdict.
* [Two large hidden rows](LARGE-PAIR-BUDGET.md) admit a
  weighted gradient budget, even at arbitrarily small weight
  on the readout derivative. The mixed-start budget is now of
  order $A_0^2/H^6$. A correct-only start needs no such bound.
  With [one smaller row and one high activation](LABEL-DISPARITY.md),
  a finite height gap and a truncated readout potential bound
  the residual sum without any assumption on the initial signs.
* [Mixed switches through changes of row and sign](SWITCH-RADIAL-TRANSFERS.md)
  allow either readout to become the larger one and remove the
  cumulative linear residual budget of the preceding result.
  For a readout cap $H$ and deep cutoff of order $H^{-2}$,
  the remaining scaled gradient and deep residual budget is
  a small multiple of $A_0^2/H^{14}$. A mixed switch suffices
  for the initial geometry. Pure switches need a separate proof.
* [Radial control starting at a mixed switch](MIXED-SWITCH-RADIAL.md)
  bounds the loss of squared readout norm and both linear
  residual sums with polynomial dependence on the segment
  parameters. It assumes opposite fixed signs, one amplitude
  ratio bound, the specified initial separation and two
  movement budgets. There is no hidden-height restriction.
* **[Unbounded parameters with square-summable hidden updates](DIRECTIONAL-MOVEMENT.md#3-a-verdict-on-the-unbounded-part).**
  At any finite width, positive diversity and **any** fixed
  positive step, these two conditions imply unbounded units
  of both signs and probe logit tending to minus infinity.
  The accompanying sufficient movement test at small steps uses
  actual gate displacements and allows unbounded readouts.
  This leaves trajectories with divergent squared hidden motion
  and bounded endpoint ties to analyze.
* [A test on two training inputs](TWO-INPUT-OVERLAP.md)
  gives a polynomial step condition $\eta H^{18}\le c$ for
  width-two convergence with readout cap $H$. It suffices
  to exclude a simultaneous large wrong activation and
  a large weighted contribution on a shared light input of
  the same smaller row. A separate condition covers arbitrary
  finite widths without any bound on negative margins.
* [Lagged loss comparisons](LAGGED-DEEP-GAIN.md) bound squared
  residual mass on deep gates at any fixed finite width, with
  arbitrary hidden heights and changing masks. The error is
  $O((Q+D)/N)$ beyond initial and endpoint terms when
  $\eta H^2N^4$ and $\eta N/\gamma$ are small. Here $H$ bounds
  only the readout norm. A further estimate is needed to control
  the full linear residual sum $D$.
* [Weighted activation and curvature criteria](WEIGHTED-HEIGHT-DRIFT.md)
  at width two allow arbitrarily large positive heights. If the
  readout norm is bounded by $H$, sufficient conditions for
  convergence on a tail are $\eta H^8\le c$ with
  $\sqrt{\beta_i}\|z_i\|\le H$, or $\eta H^9\le c$ with
  readout Hessian norm at most $H^2$ at the discrete vertices.
  The latter allows large updates across the decision boundary.
* [Contraction lengths in any fixed dimension](FINITE-WIDTH-CONTRACTIONS.md)
  give a drift bound under $\eta H^4\le c$ at any finite
  width with arbitrary switches, also for singular
  readout curvature. This gives convergence on a capped
  tail but does not decide every limiting probe tie.
* **Width two with $\eta H^2$ small.** The
  [quadratic cap theorem](QUADRATIC-CAP-DRIFT.md)
  controls finite drift for arbitrary gate switches and
  every positive diversity, requiring only a bound $H$
  on readout norm and positive training heights. In
  the three selection ranges below the initial cap now
  grows as $\eta^{-1/2}$ and the Gaussian probability
  gap is $O(\exp(-c'/\eta))$ at fixed scale. This
  leaves the full-support fixed-step limit open.
* **Width two from an initial cap.** For every fixed cap on
  the initial readout norm and rectified training gates, the
  [ordinary limit on this event](INITIAL-CAP-WIDTH-TWO.md)
  holds at sufficiently small fixed steps depending on the cap,
  for $0<\varepsilon<28/55$ at length four,
  $0<\varepsilon<110/239$ at length five and
  $0<\varepsilon<16/37$ at length six. The answer is the
  sum of positive finite stopping probabilities. There is
  no assumption on later radii or signs. The original Gaussian
  law has oscillation tending to zero as the step tends to zero.
  A fixed-step conclusion on its full support is still open.
* **Finite decisions at width two.**
  The [extra escape tests](FINITE-ESCAPE-DECISION.md)
  terminate almost surely on the unbounded class with at
  least one unbounded row of eventual sign. In the stated
  low-diversity ranges at lengths four and six the combined
  rule gives two-sided computation on the growing initial cap.
  Its limiting probability gap on the full Gaussian law is
  at most $C\exp(-c\eta^{-1/19})$. The three length ranges
  do not have identical termination guarantees.
  The [eight-coordinate calculation](WIDTH-TWO-INTERVALS.md)
  uses rational intervals, with separate initial estimates for
  the conditional and unrestricted probabilities. Its
  small-step and termination promises remain explicit.
* [Adaptive intervals](ADAPTIVE-CAP-DRIFT.md) give
  $\eta H^3\le c$ at width two without a fixed-mask
  assumption. The resulting Gaussian error in the same
  three selection ranges is $O(\exp(-c'\eta^{-2/3}))$.
* [Quartic readout potential](QUARTIC-READOUT-DRIFT.md)
  at width two gives $\eta H^4\le c$ with arbitrary masks
  and deaths, and Gaussian error $O(\exp(-c'\eta^{-1/2}))$
  in the three selection ranges above. It allows an initial
  cap of order $\eta^{-1/4}$, leaving full support open.
* [Residual scales along the hidden path](RESIDUAL-SCALE-DRIFT.md)
  give a sufficient step condition $\eta H^6\le c$ at
  arbitrary finite width and with changing masks. For
  the three width-two selection ranges this improves the
  Gaussian error to $O(\exp(-c'\eta^{-1/3}))$.
* [Drift under arbitrary activation changes](SHARPER-CAP-DRIFT.md)
  improves the sufficient cap condition to $\eta H^{10}\le c$.
  The gain estimate has an endpoint penalty independent of
  the smallest positive residual. At width two this yields
  a Gaussian error of order $\exp(-c\eta^{-1/5})$ in the
  three stated length and diversity ranges.
* **Stretched exponential bound on the Gaussian law.**
  The [polynomial-cap estimate](POLYNOMIAL-CAP-DRIFT.md)
  controls cumulative motion at any fixed finite width under
  a readout and rectified activation cap $H$ for $\eta\le c H^{-38}$.
  It permits arbitrary negative depths. For width two in the
  three ranges above, the probability of failure to stabilize,
  the oscillation and the upper-limit gap to the positive
  stopping sum are all $O(\exp(-c'\eta^{-1/19}))$ with fixed
  Gaussian scale. This still permits positive error at fixed step.
* **A power bound on the original Gaussian law.** At width two
  in the same three ranges, the [growing-ball argument](GROWING-GAUSSIAN-BALLS.md)
  bounds the probability of failure to stabilize, the oscillation
  of the strict-verdict probabilities and their upper-limit gap
  to the positive stopping sum by $O(\eta^p)$ for every
  $0<p<1/(9(2L+1)\sigma^2)$ as the step tends to zero.
  Almost-sure stabilization holds on the ball of initial
  squared norm at most $\gamma\log(1/\eta)$ for any fixed
  $0<\gamma<2/(9(2L+1))$ and sufficiently small fixed step.
  The full-support error bound at a given step is positive.
* [Almost-sure finite decision at positive diversity](POSITIVE-DIVERSITY-FINITE-DECISION.md)
  gives a two-sided computation under a small-step promise at width
  one. It covers all real $0<\varepsilon<28/55$ at length four,
  $0<\varepsilon<110/239$ at length five and $0<\varepsilon<16/37$
  at length six, including [the negative-probe endpoint at $6/19$](L6-SIX-NINETEENTHS.md).
  The [interval implementation](o8_positive_decision.py) uses exact
  rational inputs. The cost of fine grids is high.
* [Two returns at the switching boundary](WEAK-RETURNS-AND-CURVATURE.md)
  remove the arithmetic test for mixed double ties. For every
  fixed $\delta>0$ the bounded positive switching term at lengths
  five and six is restricted to $Q<\delta$ at sufficiently small
  steps depending on $\delta$. This leaves the low-curvature case.
* At low curvature the [rational rotation argument](RATIONAL-SWITCH-RETURN.md)
  excludes a recurrent single gate at reduced slope $p/r$ with
  $|2p-r|>1$. The [dyadic argument](SYMMETRIC-SWITCH-RETURN.md)
  covers the symmetric slope $1/2$. The [odd-denominator theorem](ODD-SWITCH-RETURN.md)
  resolves the remaining rational slopes and the two endpoints in
  the length-five and length-six application. Thus at every fixed
  rational positive diversity, for sufficiently small fixed step,
  these two width-one probabilities equal the first-death sum.
* [Permanent activity tests](FINITE-ACTIVITY-TESTS.md) give
  two-sided finite-horizon bounds at any width and length for
  $0<\eta\le1/(512(2L+1)^3)$. Tested units stay live even with
  other units interacting. Once each unit is dead or tested the
  final probe verdict is determined. The limiting gap is precisely
  the mass on which the test never stops. At width one in the
  reversal regime this is the mass of bounded never-dead paths.
* [Eventual readout signs at any width](EVENTUAL-SIGNS-AT-ANY-WIDTH.md)
  imply convergence of the total probe logit in the extended
  reals. An unbounded negative unit forces the limit to minus
  infinity. Otherwise only bounded survivors with vanishing readout
  can disturb the monotone part of the probe. On this event a
  frozen probe with active gate rules out cancellation to zero
  almost surely.
* [Interacting bounded survivors](INTERACTING-BOUNDED-SURVIVORS.md)
  and the [quiet interval analysis](QUIET-STRETCH-EXCLUSION.md)
  give almost-sure eventual probe decisions at arbitrary finite
  width and sufficiently small fixed step whenever at least one
  unit is unbounded and all unbounded units eventually fix their
  signs. The bounded units can interact with no prior sign
  assumptions. The remaining trajectory classes are entirely
  bounded networks and networks with unbounded reversing units.
* [The leftmost positive residual](LEFTMOST-POSITIVE-RESIDUAL.md)
  has divergent time sum whenever the unbounded units form
  a nonempty group of eventual positive sign. At any finite
  width this makes the limiting strict verdict on that class
  exactly positivity of the frozen offset, up to a null set.
* [The two extreme positive residuals](TWO-EXTREME-RESIDUALS.md)
  both have cumulative order $\log\log n$ when all unbounded
  units have eventually positive readout and there is at least
  one. Every other positive example has summable residual.
  The largest escaping readout has order $\sqrt{\log n}$.
  This uses the actual discrete step and allows bounded companions.
* [Smaller reversing groups](SMALLER-REVERSING-GROUPS.md)
  are also covered when the other units have squared norm of
  smaller order than the sign-stable unbounded group. For a single
  locked sign a subsequence condition on the historical maximum
  already rules out an unbounded reversing unit.
* [A reversing unit beside a locked one](FORCED-REVERSAL-BUDGET.md)
  cannot be unbounded at sufficiently small fixed steps. At width
  two this settles the unbounded case with at least one unbounded
  unit of eventual sign. The [additive forcing estimate](ADDITIVE-REVERSAL-CHARGE.md)
  extends the verdict to any number of unbounded eventual-sign
  partners and one other survivor. The historical squared norm of
  an infinitely reversing unit is controlled by offset variation
  and residual-weighted offset size, with a coefficient of order
  the step squared. No common trajectory radius is needed here.
* [Square-summable residual perturbations](SQUARE-SUMMABLE-RESIDUAL-ERRORS.md)
  extend this conclusion to **every unbounded trajectory with at
  most one infinitely reversing survivor**, up to a null set. More
  generally the bounded companions may themselves reverse provided
  $\sum_k a_{j,k}^2R_{j,k}$ is finite for each, with $R_{j,k}$
  the active residual sum. This result holds at any finite width
  with a sufficiently small fixed step depending only on the data
  and width.
* [Two infinitely reversing readouts](TWO-REVERSERS-LARGE-READOUTS.md)
  cannot keep reaching new large readout records when the largest
  training gate is at most a prescribed multiple of the joint
  readout magnitude. The step bound depends on that multiple.
  Unbounded growth dominated by large activations remains open.
* [A common residual clock for changing masks](MOVING-MASK-CLOCK.md)
  extends the pair estimate with a charge for the
  distance of switched gates from the activation plane.
  Opposite terminal signs can cancel in the signed
  version. No estimate here bounds that cost on all paths.
* [Size at entry into fixed masks](FIXED-MASK-ENTRY.md)
  forces $1+\|a\|^2+Z^2\ge c\eta^{-3}\log(1/\eta)$
  at every state of a nonconverging fixed-mask tail with
  both surviving readouts reversing infinitely often.
  For nonnested masks the lower bound is $c\eta^{-19/6}$.
  The corresponding Gaussian estimate allows arbitrary
  mask changes during an initial $O(\eta^{-2})$ steps.
  It gives no such bound for arbitrarily late stabilization.
* [Power lower bounds on residual peaks](POWER-PULSES.md)
  give $\eta |a_j|^2 R_j\ge c\eta^{-1/6}$ on most squared
  movement in the nonnested fixed-mask case, with exponent
  $2/3$ under the stated contact hypothesis. Divergence
  would require at least $c\eta^{-4/3}$ row sign runs
  per late doubling of squared movement.
* [Hinge and movement conditions together](HINGE-MASKS.md)
  exclude another 3,824 ordered mixed-mask pairs at length
  four for two infinitely reversing survivors on a fixed
  tail. Of 17,689 pairs, 3,278 pass both necessary tests.
  The negative-work estimate also forces long windows with
  substantial opposing pressure on the smaller readout.
* [Uniform excursions around concentrated residuals](CLOCK-EXCURSIONS.md)
  force $\eta R_j |a_j|^2\ge c\log(1/(\eta p))$ on
  most of the squared movement for a divergent fixed-mask
  pair. Parameter variations and the tested readout
  derivative stay within $O(\eta f)$ throughout a
  residual-time neighborhood on both sides.
* [Full activation ordering](FULL-HEIGHT-AT-REVERSAL.md)
  removes the wrong-label span condition for nonnested
  fixed masks. On a putative divergent path it forces
  almost complete cancellation of total squared readout
  and hidden steps while their simultaneous movement
  has small weight. Some nested masks are covered too.
* [Small readout derivatives and simultaneous contacts](FIXED-MASK-CONTACTS.md)
  show that the readout derivative is small compared
  with the same row's hidden speed on most of its
  squared movement. At length four the additional tests
  exclude 126 further ordered pairs, leaving 7,102.
* [Affine constraints for fixed masks](FIXED-MASK-CONES.md)
  remove the height ratio assumption for a geometric
  class of pairs. At length four, exact arithmetic excludes
  10,461 of the 17,689 ordered mixed-mask pairs from the
  nonconvergent two-reversal case under the stated step
  hypotheses. This count is not a probability.
* [Reciprocal activation heights](RECIPROCAL-HEIGHTS.md)
  force a large partner gate on almost all of the squared
  residual movement if two fixed-mask reversing rows fail
  to converge. This excludes the event under the specified
  wrong-label span and comparable-height conditions. A
  separate sign-run inequality uses only the absence of
  new correct activations before the next reversal.
* [Radial drawdown](RADIAL-BLOCK-COST.md) needs only
  the largest drop in the joint squared readout norm on
  each selected block, with the previous quadratic running
  term. Transfers between readouts need no separate charge.
  [Residual time on fixed masks](FIXED-MASK-RESIDUAL-TIME.md)
  removes the weak running term on every block of a
  fixed-mask tail, even at small active residuals. It
  confines possible divergence to sparse row contributions.
* [Persistent blocks](PERSISTENT-BLOCKS.md) remove the weak
  running cost on sufficiently long cancellation blocks.
  This trades it for a discounted charge at correct gates
  that recently closed and have large residual relative to
  their row. The charge can arise outside the blocks.
* [Quadratic block cost](QUADRATIC-BLOCK-COST.md) removes
  gate motion from selected intervals entirely. It uses
  only squared readout drawdowns and residuals weighted
  by squared readouts. Outside the intervals the height
  cutoff is relative to the smaller readout, so more
  steps can be charged there.
* [One-sided changes near the gate threshold](CLIPPED-GATE-DRAWDOWNS.md)
  replace the weak row's linear residual weight by its square
  on selected cancellation blocks. Besides the readout drawdowns,
  the estimate charges only adverse changes of clipped weak
  preactivations. It permits large unmeasured excursions far from
  zero. The accumulated cost over many blocks remains open.
* [Grouped displacement](GROUPED-DISPLACEMENT.md) and
  [one-sided squared-readout changes](GROUPED-DRAWDOWN.md)
  allow a long cancellation interval to be paid by
  the maximum drop of each squared readout plus the
  radius times net hidden displacements. For the long
  example this cost divided by the squared scale tends
  to zero even though the previous work cost diverges
  in those units. General repeated costs remain open.
* [Expansion and Gaussian probability of long balance](BALANCE-EXPANSION.md)
  give a tangent expansion test near a weak-readout
  axis. On the explicit family below, actual differences
  expand as well. The logarithmic probability is
  asymptotically $-3rn$ at the long horizon with seven
  starting coordinates fixed. For the specified full
  Gaussian neighborhood its leading cost instead comes
  from the second hidden vector. Neither calculation
  controls arbitrary returns from other initial states.
* [Long intervals of near balance](LONG-BALANCE-INTERVALS.md)
  pass all the remaining local tests for exponentially
  many true steps at any fixed positive step size.
  Accumulated hinge work divided by the initial squared
  readout can diverge across this family even though
  normalized squared motion tends to zero. Each finite
  example persists on an open set, with no uniform
  probability bound. It does not establish infinite
  reversals or failure of the probe limit.
* [Exclusive heights and two gradient tests](EXCLUSIVE-HEIGHT-TEST.md)
  restrict the high cost to a weak-exclusive mistake
  of height at least a fixed fraction of the joint
  readout, with sufficiently small readout gradients
  at both the current and the next state. The
  [one-step example](ONE-STEP-BALANCE.md) realizes
  exact instantaneous readout balance at every length
  and positive diversity, then loses it after one
  simultaneous step. Other persistent balances remain open.
* [Actual negative work near a readout axis](HINGE-COST-AT-THE-AXIS.md)
  combines the two wrong-height condition with the
  signed clock. The cost now uses the actual hinge
  $\sum_i\omega_i[-m_i]_+$ at the remaining high
  states. This preserves the weak readout factor even
  when it tends to zero. Summability remains open.
* [Two wrong activation maxima](TWO-WRONG-HEIGHTS.md)
  remove the remaining cost when both wrong maxima
  are at most $T A$, with any fixed $T$ chosen before
  the step bound. The proof counts successive large
  excursions and controls sign changes in the intervening
  low portions using weighted readout increments.
* [Height-weighted exclusive mistakes](HEIGHT-WEIGHTED-CLOCK.md)
  reduce the high cost of a small negative activation
  in proportion to its height. The argument uses
  small-hinge anchors and signed contributions from
  exclusive inputs, even on intervals with no exact
  zero of the hinge.
* [High cancellation and collinearity](HIGH-CANCELLATION.md)
  use a [relative-offset bound](RELATIVE-OFFSET-ESTIMATE.md)
  to exclude shallow dominant wrong gates from the
  remaining high cost. At charged states the larger
  readout's wrong maximum is strictly canceled by its
  partner. Only the smaller row makes negative margins,
  and the active inputs with appreciable residual are
  collinear for suitably chosen cutoffs. The note gives
  static examples at every length. Summability of this
  more restricted cost remains open.
* [Repeated high excursions](REPEATED-HIGH-EXCURSIONS.md)
  remove the separate positive radial cost. For two
  infinitely reversing survivors the remaining high
  cost requires **all three** of low coverage, a
  negative margin and both activation maxima exceeding
  $K A$. Here $K$ is any prescribed constant, for a
  sufficiently small step depending on it. Summability
  of this remaining term is open.
* [A clock for exclusive inputs](EXCLUSIVE-INPUT-CLOCK.md)
  removes **all nonnegative-margin states** from the
  high residual cost for two infinitely reversing rows.
  For small enough fixed coverage threshold, a remaining
  charge requires a negative margin on an input active
  only on the smaller-readout row. No positive radial
  term is needed for this bound. Such negative margins
  have not been excluded in general.
* [Either row and two disjoint high costs](EITHER-ROW-AND-RADIAL-COST.md)
  removes the readout ordering from the next condition.
  It suffices at high states that $\min_j Z_j\le K A$,
  or that a row with $|a_j|\ge bA$ has a wrong gate
  at least a fixed fraction of the largest activation.
  These alternatives can alternate. The first-passage
  estimate confines the positive radial cost to a finite
  range of the smaller gate maximum relative to $A$.
* [High excursions with one bounded activation maximum](DOMINANT-ACTIVATION.md)
  prove convergence for two infinitely reversing survivors
  if, at all sufficiently late high states, some row of
  largest readout magnitude has $Z_j\le K A$ for fixed $K$
  at sufficiently small step. Its partner is unrestricted.
  Outside coverage the estimate charges both positive
  radial increments and the low-coverage residual term.
* [A necessary wrong activation](MACROSCOPIC-WRONG-GATE.md)
  for two infinitely reversing survivors needs no readout
  cap. On the tail at large norm, every row carrying a
  prescribed positive fraction of the joint norm in its
  hidden vector must see both labels and have a wrong
  gate larger than a fixed multiple of its own readout
  magnitude. The step can depend on the prescribed fraction.
* [First passage on the active residual clock](RESIDUAL-CLOCK-FIRST-PASSAGE.md)
  bounds the whole historical squared norm and the sum of
  squared steps for two reversing units by a charge restricted
  to times when the smaller readout alone covers almost all
  active residual. Finite total charge implies convergence.
* [Cancellation at an active wrong gate](CANCELED-WRONG-GATES.md)
  narrows the obstruction at bounded readouts without a gate cap.
  The remaining charge requires that a much smaller opposite
  readout correct a wrong gate of the larger one and cover an
  exclusive input with small margin. Pointwise readout gradients
  can vanish on such states. Persistence is unresolved.
* [Cancellation and gate switching](CANCELLATION-AND-SWITCHES.md)
  cannot occur together under the specified thresholds.
  With bounded readouts, a nonconvergent pair must alternate
  between these two types infinitely often. This places no
  bound on gate heights.
* [Returns to the same row](SAME-ROW-RETURNS.md) remove
  from the alternation bound those switches with a substantial
  wrong gate followed by cancellation on the same row.
  For bounded readouts, summability of squared readout
  norms at the remaining switches suffices for convergence.
  There is no lower cutoff on the readout norm.
* [Intervals from mixed switches](MIXED-SWITCH-INTERVALS.md)
  eliminate all switch charges when the switching row
  activates both labels. Only the squared amplitudes at
  switches from correct-only activity followed by cancellation
  still need summability for the bounded-readout argument.
* [Correct-only activity at large hidden norm](CORRECT-ONLY-LARGE-ROW.md)
  forces the readout to keep its sign on a bounded-readout
  segment. Thus the remaining switches for two survivors
  require a bounded hidden row, a much larger same-sign
  partner covering its active inputs and an active wrong
  input on that partner.
* **[Convergence under a readout bound alone](BOUNDED-READOUT-CONVERGENCE.md).**
  At any length $L\ge4$ and positive diversity, exactly
  two survivors converge to a balanced zero-readout
  endpoint almost surely on an eventual joint readout
  cap $H$, at sufficiently small fixed step depending on
  $H$ and the data. No hidden gate cap or summability
  of switch charges is required. The deterministic finite
  interval estimate also removes all low-readout charges
  from the first-passage bound for two reversing units.
  This does not decide arbitrary probe ties or give
  convergence for unbounded readouts.
* [Averaged loss drift without a cap](AVERAGED-LOSS-WITHOUT-A-CAP.md)
  forces convergence to a balanced endpoint or an arbitrarily
  small upper bound on mean active residual weighted by squared
  readouts, for a sufficiently small fixed step depending on
  that bound. There is no assumption on trajectory size, masks
  or readout signs. The step can be chosen for all finite widths.
* [A correct gate closing](CORRECT-GATE-CLOSURE.md)
  can increase loss by a fixed amount even as the
  squared speeds on both consecutive states tend to zero.
  This excludes one local estimate, leaving cumulative
  control and the probability question open.
* [Persistence of active residuals](RESIDUAL-PERSISTENCE.md)
  bounds the summed lag correlations of each row's
  readout-weighted residual using squared hidden movement
  and exposure at recently deactivated correct gates.
  For a nonconvergent reversing pair, persistence on long
  windows requires a large cost at these inactive gates.
* [Dyadic loss drift](DYADIC-LOSS-DRIFT.md) gives an explicit
  bound $O_L(\log\log(1/\eta)/\log(1/\eta))$ on that upper
  residual average for nonsquare-summable trajectories, uniformly
  in initial state and finite width. The proof sums exact
  two-time comparisons, charging each gate from its first change.
* [Geometric convergence with interacting units](MULTI-LIVE-BOUNDED-CONVERGENCE.md)
  holds inside a prescribed terminal radius at a step sufficiently
  small for that radius, with simultaneous gate and readout sign
  changes allowed. It gives a strict loss test for death or exit.
  A zero limiting probe logit still needs a separate sign analysis.
* [Vanishing activation rows](VANISHING-ACTIVATION-ROWS.md)
  replace the radius bound for geometric convergence by an
  upper bound on **rectified training gates alone**, for steps
  sufficiently small for that bound. A live unit whose entire
  limiting activation row is zero eventually keeps both its
  readout sign and mask. At any finite width the event that
  any units survive but all their training activations vanish
  is null at sufficiently small steps depending only on the
  width, length and positive diversity.
* [Angular limits](BOUNDED-ANGULAR-MODES.md) force eventual
  readout signs for two bounded survivors in a prescribed ball
  with limiting training overlap bounded below, at sufficiently
  small steps depending on those bounds. The [hidden slice
  estimate](HIDDEN-SLICE-VOLUME.md) controls the cost of a fixed
  mask word even with a singular limiting activation Gram matrix.
* [Two bounded survivors with overlap](TWO-BOUNDED-OVERLAP.md)
  have a definite strict verdict under the radius and overlap
  bounds and the three low-diversity ranges above. This event
  has measure zero at lengths four and six. At length five
  the unresolved simultaneous switching patterns still give
  an eventual verdict. The proof combines [coupled rational
  returns](COUPLED-RATIONAL-RETURNS.md) with the
  [symmetric switching case](COUPLED-SYMMETRIC-RETURN.md).
* [Two survivors with zero limiting overlap](ZERO-OVERLAP-BOUNDED-PAIR.md)
  form a null event under an activation cap and sufficiently
  small step for the same low-diversity intervals. This covers
  one limiting row vanishing while the other still has
  strictly positive activations.
* [Uniform two-survivor verdict](UNIFORM-TWO-BOUNDED-ROWS.md)
  combines these results **without an overlap assumption**. Under
  a prescribed activation cap and sufficiently small fixed step
  for that cap in the three low-diversity intervals, exactly two
  survivors have probability zero at lengths four and six. At
  length five they give verdict one exactly when the frozen
  contribution is positive, up to a null set. Thus at width two
  they contribute no positive verdict.
* [Curvature of convergent pairs](CONVERGENT-PAIR-CURVATURE.md)
  gives a radius-free almost-sure upper bound on the larger
  eigenvalue of the step-scaled activation Gram matrix at any
  positive diversity. At the three low-diversity ranges above,
  pairs with positive overlap and spectrum separated from zero,
  two and the trace resonance have a null basin under the
  specified small-step conditions.
* [Quadratic trace strip](TRACE-STRIP.md) reduces the excluded
  neighborhood of trace two to $|2-\operatorname{tr}Q|<K\eta^2$
  when the eigenvalues stay away from zero and two and the
  overlap is positive. A length-five example in that strip
  admits every weak pair sequence at the level of exact
  derivative products. It obstructs the counting method and
  gives no nonlinear counterexample.
* [Comparable curvature scales](COMPARABLE-PAIR-SCALES.md)
  extend the convergent-pair verdict to arbitrarily small
  positive eigenvalues with a fixed lower ratio, under the
  separation conditions from two and trace two. The disjoint
  case below curvature one with a fixed gap has a null basin.
* [Separated curvatures](SEPARATED-PAIR-SCALES.md) cover
  positive-overlap convergent pairs with $K\eta\le q_-\le q_+/4$
  even when $q_-/q_+$ is arbitrarily small, for $q_+$ below
  two with a fixed gap and trace separated from two. Here $K$
  is a sufficiently large constant.
* [Nearly singular pairs](NEARLY-SINGULAR-PAIR.md) include
  $0\le q_-\le K\eta$ for any fixed $K$, with $q_+$ sufficiently
  small. Together these estimates cover all convergent pairs with
  positive overlap and sufficiently small $q_+$ in those three
  low-diversity ranges. This includes rank one. Such pairs form a
  null event at lengths four and six and have the strict verdict
  of the frozen offset almost surely at length five.
* [One fast contracting direction](FINITE-FAST-CURVATURE.md)
  excludes convergent positive-overlap pairs with $q_-\le K\eta$
  and $q_+$ in a fixed compact subinterval of $(0,2)$. Combined,
  the verdict results now hold for all convergent positive-overlap
  pairs with $q_+\le2-\delta$ and $|q_++q_--2|\ge\delta$
  for any fixed $0<\delta<1/4$, at sufficiently small steps
  depending on the cutoffs and data.
* [Disjoint limiting supports](DISJOINT-PAIR-SCALES.md)
  give a null event whenever the two survivors converge,
  $Q_{12}=0$ and $q_+\le 1-\delta$ for fixed $0<\delta<1/4$.
  This covers arbitrary separation of the two eigenvalues,
  including $q_-=0$. Thus the strict verdict for convergent
  pairs at $q_+\le1-\delta$ no longer needs an overlap condition
  in those three low-diversity ranges.
* [Two simultaneous denominator-three gates](DOUBLE-ODD-RETURN.md)
  have a null basin at length five in the stated low-diversity
  range for convergent pairs with $q_+\le2-\delta$, at
  sufficiently small steps. The proof gives a strict improvement
  to the per-row odd word count even at different reset times.
* [Two simultaneous symmetric gates](TWO-SYMMETRIC-RETURNS.md)
  have a null basin at length five for convergent pairs at
  sufficiently small scaled curvature. The proof permits
  independent offsets of the two dyadic words. In the small
  curvature regime this leaves the mixed pair of fractions
  $1/2$ and $2/3$ in the length-five convergence analysis.
* A [mixed weak return](MIXED-WEAK-RETURN.md) has two
  independent linearized choices every 48 steps even on a
  single contracting direction. The [logistic correction](MIXED-LOGISTIC-CORRECTION.md)
  shows that the true dynamics at these endpoints eventually
  force one choice on this class of words. The class has
  zero basin. General mixed itineraries remain open.
* [Complementary mixed blocks](COMPLEMENTARY-MIXED-BLOCKS.md)
  have a null basin for any fixed block length under the
  specified spectral conditions. This includes a neighborhood
  of the preceding tuned 48-step example. A common step
  for arbitrary block lengths is not established.
* [Quadratic approaches for mixed pairs](MIXED-QUADRATIC-APPROACH.md)
  give a necessary condition without any periodicity
  restriction under a fixed bound on the unscaled Gram
  matrix. Almost surely such a mixed pair must reach
  $|Z_1|\le M\eta\|A\|^2$ with lower frequency at least
  $a\eta/\log(1/\eta)$ for sufficiently small fixed step.
  The proof compares different symmetric words on a
  two-dimensional slice. More frequent contacts remain open.
* [Rank tests for mixed contacts](MIXED-CONTACT-RANK.md)
  force a finite derivative product preserving a nonzero
  subspace of the first normal's kernel. The necessary
  determinant is a nonzero polynomial for 120 specified
  word descriptions. This does not exclude an endpoint
  on a zero set, or settle arbitrary products.
* [A linear trajectory with the prescribed masks](MIXED-LINEAR-TRAJECTORY.md)
  excludes the mixed case without a periodicity assumption
  for bounded unscaled Gram and $h_2\ge K\sqrt\eta$, at
  sufficiently small fixed step. Here $h_2$ multiplies
  $(118,-9,-25)$ and $h_1$ can be arbitrarily small.
  The proof uses a density lemma for finite matrix products
  and a strictly signed quadratic logistic correction.
* [Four-step cancellation](MIXED-FOUR-STEP-CORRECTION.md)
  improves this to $h_2\ge K\eta$ at the same fixed-cap
  scope. A remaining positive-measure case must also have
  $A_1/A_2\le K'\eta$ on a set of positive lower density.
* [Growing activation scales](MIXED-GROWING-SCALES.md)
  exclude mixed pairs for $K\eta\le\|Q\|\le\delta\sqrt\eta$.
  In particular the entire growing initial cap at width
  two is now covered by the preceding reduction to a small
  second height for the convergent mixed case. Its possible
  positive probability remains unresolved.
* [Projected estimates for mixed pairs](MIXED-SPECTRAL-ESTIMATES.md)
  extend this to $K\eta\le\theta\le\delta$ when
  $\theta^3\le\delta(\eta+\sigma)$ or $h_2\ge h_1$,
  with $\sigma,\theta$ the smaller and larger eigenvalues
  of $Q$. The remaining sector there has $h_2/h_1=O(\theta)$.
* The remaining tasks include unrestricted interacting survivors,
  lengths and diversities outside the results above, larger steps and effective
  evaluation at positive diversity. The new results are classical
  and have no end-to-end Lean certificate. Independent AI proof
  checks covered the all-length probe lemma, alternation, two-step
  instability and the length-four argument. They do not constitute
  external editorial acceptance.

## Extension to a random time at any finite width

Use a positive diversity and the sufficiently small fixed
step hypotheses for the width-one verdict. These include
every diversity at lengths four through eight, and at any
length all diversities outside $E_+$ of the
[finite-exception theorem](FINITE-EXCEPTION-SELECTION.md).
Let $\tau$ be the first iterate with at most one train-live unit,
or infinity if none. Training death of a unit is absorbing. Then
the probe decision has an almost-sure limit on $\{\tau<\infty\}$,
including when all units were live initially.

Indeed fix a finite reset time and a possible remaining index.
The full parameter law then is absolutely continuous by the
[finite-time argument](ZERO-DIVERSITY-FINITE-DECISION.md). Restricting
to the event that this is the first reset and projecting to the
remaining four coordinates gives a subprobability absolutely
continuous with respect to Lebesgue measure. The exceptional
width-one set is Lebesgue null since the width-one Gaussian density
is everywhere positive. After reset only that unit contributes to
training. Sum over the countably many reset times and indices.

Let $D_f$ denote eventual complete training death, with $F_{\rm final}$
the frozen probe on that event. On $\{\tau<\infty\}\setminus D_f$
let $Z$ denote the frozen probe offset from all other units,
and $U_-$ the case of a negatively signed unbounded survivor on a
tail. The latter forces the total probe to minus infinity. An unbounded
survivor has eventual fixed sign by the reversal endpoint theorem.
A positively signed unbounded survivor eventually contributes zero
by the tilted barrier. A bounded survivor contributes a quantity
tending to zero (by the endpoint theorem for infinitely many reversals,
or signed separator summability otherwise). At zero offset apply the
single-neuron verdict. Write $\mathcal B_\tau$ for the bounded
switching event in that theorem applied to the survivor at
reset. It can be taken empty up to null sets at length four,
at rational diversity through length eight or outside $E_+$,
and in the real interval
of the two-sided computation result. Thus, writing $f_k$ for
the total probe,
\[
 \begin{aligned}
 \lim_k\Pr(\tau<\infty,\ f_k>0)
 &=\Pr(D_f,\ F_{\rm final}>0)\\
 &\quad+\Pr(\tau<\infty,\ D_f^c,\ U_-^c,\ Z>0)\\
 &\quad+\Pr(\tau<\infty,\ D_f^c,\ \mathcal B_\tau,\ Z=0).
 \end{aligned}
\]
No independence of the offset and the survivor after a reset is
used. This formula isolates the remaining problem on paths retaining
at least two live units forever.

Under the stronger finite-decision promise of the
[width-one theorem](FINITE-EXCEPTION-SELECTION.md#1-statement),
the [any-width stopping rule](FINITE-ACTIVITY-TESTS.md#3-two-sided-probability-bounds)
has an additional guarantee. Write $T$ for its stopping time.
Then $\Pr(T=\infty,\tau<\infty)=0$. Indeed, after a finite
reset either every row dies or the remaining row almost surely
has unbounded parameters and eventually passes the permanent
activity test. Hence the limiting gap of the two finite bounds
is $\Pr(T=\infty,\tau=\infty)$. This can be smaller than
$\Pr(\tau=\infty)$ since all surviving rows may pass the test
while two or more remain live. No almost-sure stopping result
on that latter event is assumed.

For example at length four and width two the initial part $\{\tau=0\}$ alone has
mass $2D-D^2=0.44604713866\ldots$, where $D=0.25571990397\ldots$
is the [spherical training-death probability](TILTED-PROBE-BARRIER-AND-LIVE-SWITCHING.md).
This is the mass covered, not the probability of a positive verdict.
For width $m$ the initial mass is $D^m+m(1-D)D^{m-1}$. In particular
the possible difference of the full limsup and liminf at width two
is at most $(1-D)^2$, or more sharply $\Pr(\tau=\infty)$.

## Finite replays

Run from this directory with Python 3.12 and SymPy. These check
identities, exact finite geometry and parameter inequalities. The
infinite-time and measure-zero arguments are in the proofs above.

~~~text
python -B verify_o8_bounded_offsets.py
python -B verify_o8_origin.py
python -B verify_o8_limit_masks.py
python -B verify_o8_effective_step.py
python -B verify_o8_probe_ties.py
python -B verify_o8_alternation.py
python -B verify_o8_period_two.py
python -B verify_o8_near_critical.py
python -B verify_o8_positive_ties.py
python -B verify_o8_length_four.py
python -B verify_o8_uniform_step.py
python -B verify_o8_lengths_56.py
python -B verify_o8_persistent_classification.py
python -B verify_o8_switch_entropy.py
python -B verify_o8_weak_returns.py
python -B verify_o8_stopping.py
python -B verify_o8_switch_returns.py
python -B verify_o8_odd_returns.py
python -B verify_o8_quiet_stretches.py
python -B verify_o8_extreme_residuals.py
python -B verify_o8_escape_decision.py
python -B o8_pair_decision.py --replay
python -B verify_o8_smaller_groups.py
python -B verify_o8_forced_budget.py
python -B verify_o8_two_reversers.py
python -B verify_o8_positive_decision.py
python -B o8_positive_decision.py --replay
python -B verify_o8_mixed_fans.py
python -B verify_o8_length_six_pairs.py
python -B verify_o8_multi_live.py
python -B verify_o8_dyadic_loss.py
python -B verify_o8_residual_clock.py
python -B verify_o8_pair_curvature.py
python -B verify_o8_trace_strip.py
python -B verify_o8_comparable_scales.py
python -B verify_o8_separated_scales.py
python -B verify_o8_near_singular.py
python -B verify_o8_finite_fast_curvature.py
python -B verify_o8_disjoint_scales.py
python -B verify_o8_vanishing_rows.py
python -B verify_o8_hidden_slice.py
python -B verify_o8_coupled_returns.py
python -B verify_o8_double_odd.py
python -B verify_o8_two_symmetric.py
python -B verify_o8_mixed_logistic.py
python -B verify_o8_complementary_blocks.py
python -B verify_o8_zero_overlap.py
python -B verify_o8_uniform_pair.py
python -B verify_o8_initial_cap.py
python -B verify_o8_growing_balls.py
python -B verify_o8_polynomial_cap.py
python -B verify_o8_canceled_wrong.py
python -B verify_o8_cancellation_switches.py
python -B verify_tilted_probe.py
~~~

## Relation to earlier proofs

The [additive charge](ADDITIVE-REVERSAL-CHARGE.md)
(commit `62d062a`) already proves the outside-logit
estimate and the comparison with multiple unbounded
fixed-sign partners. The [window proof](OUTSIDE-LOGIT-FORCING.md)
uses a different large-gate argument for the same charge.
These count once. The [earlier residual comparison](SQUARE-SUMMABLE-RESIDUAL-ERRORS.md)
(commit `8b4fcba`) gives the squared-error control
and the unbounded verdict with at most one infinitely
reversing survivor. The [absolute-error](SUMMABLE-RESIDUAL-PERTURBATIONS.md)
and [square-root](SQUARE-ROOT-RESIDUAL-ERRORS.md) routes
overlap with that result. In particular for
$e=\sum_i|\beta_i-\beta_i^\circ|$ the old $e^2$ charge
already follows from either of those summability hypotheses.

For the [two-row obstruction](TWO-INFINITE-MOVEMENTS.md)
the additional steps are the summation over gates **before**
squaring, using bounded hidden vectors, and retaining the
negative movement terms in the zero-charge case. The first
gives $e^2\le C_{\rm path}\sum_j a_j^2R_j^2$ for the
omitted group by finite-dimensional Cauchy–Schwarz.
It replaces $\sum_k a_j^2R_j<\infty$ in the earlier
application by finite squared hidden movement, allowing
smaller active masses. The second also yields the stated
bounded-trajectory conclusion. The strict verdict for a
bounded trajectory with zero limiting probe still requires
separate analysis.

## Publication decision

The reversal, gate and probe results use the same model and feed a
single probability law. Keep them with the O8 work. The proofs at lengths
four through six depend on the one-survivor reduction and small steps.
The full question remains open.
Retain the existing preprint and discussion unchanged during research.
