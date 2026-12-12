# MAIS-O8 — finite-width selection

The [original problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O8.md)
asks for the ordinary fixed-step probability limit and its value.
The [published v1](https://doi.org/10.5281/zenodo.25085779) is the
earlier partial result. The research below is subsequent to v1.
No new publication is claimed. The main question remains open.

## Current results and proof dependencies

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
* [Geometric convergence with interacting units](MULTI-LIVE-BOUNDED-CONVERGENCE.md)
  holds inside a prescribed terminal radius at a step sufficiently
  small for that radius, with simultaneous gate and readout sign
  changes allowed. It gives a strict loss test for death or exit.
  A zero limiting probe logit still needs a separate sign analysis.
* The remaining tasks include unrestricted interacting survivors,
  other lengths, larger steps and effective
  evaluation at positive diversity. The new results are classical
  and have no end-to-end Lean certificate. Independent AI proof
  checks covered the all-length probe lemma, alternation, two-step
  instability and the length-four argument. They do not constitute
  external editorial acceptance.

## Extension to a random time at any finite width

Fix the length-four positive-diversity hypotheses just stated.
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
or signed separator summability otherwise), and at zero offset the single-neuron verdict
excludes a positive indicator on a tail. Thus, writing $f_k$ for
the total probe,
\[
 \lim_k\Pr(\tau<\infty,\ f_k>0)
 =\Pr(D_f,\ F_{\rm final}>0)
 +\Pr(\tau<\infty,\ D_f^c,\ U_-^c,\ Z>0).
\]
No independence of the offset and the survivor after a reset is
used. This formula isolates the remaining problem on paths retaining
at least two live units forever.

For example at width two the initial part $\{\tau=0\}$ alone has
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
python -B verify_o8_multi_live.py
python -B verify_tilted_probe.py
~~~

## Publication decision

The reversal, gate and probe results use the same model and feed a
single probability law. Keep them with the O8 work. The length-four
result has a strict scope boundary and does not close the full question.
Retain the existing preprint and discussion unchanged during research.
