# O8 — interval calculation for two rows at positive diversity

[The executable](o8_pair_decision.py) implements
[the additional finite tests](FINITE-ESCAPE-DECISION.md)
on eight-dimensional boxes, the original permanent tests,
and enclosure of the probabilities by rational endpoints.
It uses the interval arithmetic of
[the zero-diversity code](verify_o8_selection.py) and the
permanent cone and data weights of
[the single-row calculation](o8_positive_decision.py).
The simultaneous update in the new file uses **both** logits
in each residual and the two old readouts for their respective
hidden updates.

This is a **promise calculation**. Its checks on $\eta$ include
the explicit coverage and cone inequalities. They do not decide
the additional sufficiently-small-step hypotheses of the
asymptotic theorems. The constants in the cap-restricted
termination result have not been evaluated numerically.

## 1. Initial estimate for the full Gaussian law

Write $D$ for the probability one unit is dead initially,
$D_0$ for the probability it is dead with inactive probe,
and $C_\pm$ for the respective probabilities of passing
the signed permanent tests at initialization.
For independent rows, the new negative test resolves every
initialization with at least one tested negative, up to a
null set. This event has probability $1-(1-C_-)^2$.
Disjointly, the event that each row is dead or tested
positive has mass $(D+C_+)^2$. On this latter event,
at least one dead row has an active probe except on a set
of mass $(D_0+C_+)^2$. Conditional on the dead gates and
on which other rows passed, the frozen sum in the active
case is a nondegenerate centered Gaussian, so contributes
equally to the two decisions. It follows that
\[
 \begin{split}
 \liminf_n q_\eta(n)&\ge
       \tfrac12\big((D+C_+)^2-(D_0+C_+)^2\big),\\
 \limsup_n q_\eta(n)&\le
       (1-C_-)^2-\tfrac12\big((D+C_+)^2+(D_0+C_+)^2\big).
 \end{split}
\]
Use the [initial angular bounds](FINITE-ACTIVITY-TESTS.md#4-the-initial-bracket-at-any-width)
$C_+>0.01322993$, $C_->0.00991319$ and the spherical
polygon formula for $D,D_0$ from the
[earlier geometry](ZERO-DIVERSITY-FINITE-DECISION.md).
The lower expression increases with $C_+$ since $D\ge D_0$.
Outward rounding to six decimals gives

| Length | Lower bound | Upper bound |
|---|---:|---:|
| 4 | 0.006907 | 0.914846 |
| 5 | 0.005442 | 0.920427 |
| 6 | 0.004369 | 0.923906 |

These are coarse initial bounds under the theorem's step
promise, valid at any fixed positive diversity and scale
with the required step restriction. They use no approximation
of the unknown stopping tail by its value at a chosen horizon.
The earlier all-step geometric bounds remain available
without the small-step promise.

### Conditional initial estimate

The two-dead event also gives a separate initial enclosure
**inside** a cap $D'>0$, without using any step promises.
Let $x=D'/\sigma$ and $H(x)$ be the probability one
standard Gaussian hidden vector meets every gate cap $x$.
Then
\[
 D\le H(x)\le h=\min\{1,\Phi(x/L),D+5x/2\}.
\]
Indeed the vertex $(1,L,1)$ has norm at least $L$.
If a row meets the cap but is not dead, one of the five
training hull vertices has preactivation in $(0,x]$.
Each such one-dimensional Gaussian has density bounded
by $1/2$. The implementation uses a rounded upper bound
on $h$, omitting the CDF candidate when $x/L>8$.

The readout cap is independent of all hidden gates and
invariant under joint readout negation. Thus given the
initial cap the two-dead positive and nonpositive masses
are respectively
\[
       (D^2-D_0^2)/(2H(x)^2),\qquad
       (D^2+D_0^2)/(2H(x)^2).
\]
The sign symmetry is still exact under the readout cap.
The two conditional lower bounds from replacing $H(x)$ by
$h$ give the first bracket in this branch. In particular,
as $x\downarrow0$ the conditional strict-positive probability
tends to $(1-(D_0/D)^2)/2$ uniformly in training time.
This assertion concerns the shrinking conditioning event.

## 2. Interval verdicts and mass accounting

The inputs to `classify` are closed boxes before multiplication
by the Gaussian scale, in the order $(a,u_0,u_1,u_2)$ twice.
A strict inequality is accepted only with an interval margin,
except that an offset with upper endpoint zero is safely
nonpositive. A step needing an ambiguous training bit ends
the box test as unresolved. A permanent test need only fire
once and is retained. The finite companion test uses the
stronger rational variant of §6 of its proof. In the presence
of a death use the frozen offset, including the sum of both
offsets if both have died. When a negative permanent test
has fired the zero verdict is also valid if the other unit
later dies.

At level $k\ge1$ use standard coordinates in $[-k,k]^8$,
precision $80+16k$ fractional bits, horizon $k$, and split
undecided boxes in cyclic order at their midpoints to depth
$8k$. The interiors of the resulting leaves are disjoint.
A node budget can stop the calculation before the tree is
complete. All untouched mass remains unresolved.
For each counted leaf the downward mass estimate multiplies
the eight enclosures of its standard normal interval masses.
The Gaussian full-law result intersects bounds across levels
and with §1. No independence between future row decisions
is assumed.

With a rational initial cap $D'>0$, the output instead
bounds probabilities **conditional** on
$\mathcal B_{D'}=\{\|a_0\|\le D',\max z_{ji,0}\le D'\}$.
Let $A,B,O$ be the lower masses certified positive inside,
certified nonpositive inside, and outside this event. Boxes
crossing its boundary are left unresolved. The denominator
$1-O$ is an upper bound on its true mass, so
\[
          [\,A/(1-O),\,1-B/(1-O)\,]
\]
is valid. No full-law initial bound is used in this branch.

On complete levels the largest undecided leaf side is
$2k/2^k$. At every fixed finite strict decision, interval
arithmetic through that time converges along shrinking
boxes, except on the finite-time null boundaries in the
[decision proof](FINITE-ESCAPE-DECISION.md#5-two-sided-probability-bounds).
Initial cap boundaries are also null for positive cap.
Boxes resolved earlier already give a valid verdict.
The total discarded mass from CDF and downward rounding
is $O(2^{8k}2^{-(80+16k)})$, by the scalar error bounds,
and the mass outside the increasing cube tends to zero.
Dominated convergence gives termination at every tolerance
under the two-sided promise at lengths four and six.
For full Gaussian support, a fixed budget always returns
an enclosure and no general termination claim is made.

## 3. Replay and use

From this directory run

~~~
python -B o8_pair_decision.py --replay
python -B o8_pair_decision.py --length 4 --eps 1/5 --sigma 1 --eta 1/4398046511104 --levels 1
~~~

The replay checks the initial inequalities, rational
companion decisions in both row orders, dead offsets,
an undecided coupled trajectory, and a box of positive
Gaussian mass whose first step freezes a positive probe
contribution beside a tested positive row. It runs one
complete 511-node level and one interrupted after 35 nodes.
The sample step is for exercising the arithmetic. It does
not certify the unknown step threshold.

Add `--cap 2` to request the corresponding conditional bounds.
The CLI uses a finite level budget. For a proved promised
instance the Python function `enclose` also accepts
`max_levels=None` with a positive cap and no node budget.
A fine eight-dimensional grid can be very expensive. The
program reports whether the requested tolerance was actually
reached. The finite checks alone do not establish an
asymptotic result. The interval rule, unconditional initial
bracket and termination reasoning received independent AI
review. The additional conditional initial estimate is
checked at three cap sizes per length by the replay.
