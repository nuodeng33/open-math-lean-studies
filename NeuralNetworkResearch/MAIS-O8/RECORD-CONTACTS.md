# O8 — a return to a thin gate at the scale of the largest readout

Use the positive-diversity one-row setting and notation of
[the record estimate](ONE-ROW-RECORDS.md), including a reset
after other training rows have died. Write $U_i=u\cdot x_i$,
$P_k=\max(1,A_0,\ldots,A_k)$ and $Z=\max_i[U_i]_+$.
Set
\[
 \eta\ge64B^2L/\omega_*,\qquad
 d=\omega_*/(64B^2L^2),\quad M=\log(1/d),\quad
 D=1+\eta+\eta^2,\quad c=d/D.
\]
Here $\eta$ is fixed, not a limit.

**Theorem.** On a live trajectory with no zero readouts and
$\limsup A_k=\infty$, infinitely many times $k$ satisfy
\[
       A_k\ge cP_k,\qquad
       0<U_{i,k}\le M/A_k
       \quad\text{for some }i\text{ with }y_i a_k>0.           \tag{1}
\]
In particular at arbitrarily large readout scales a correct
gate is positive and within $O(1/A_k)$ of zero. This conclusion
holds almost surely on survival under absolutely continuous
initialization by [the large-step argument](ONE-ROW-RECORDS.md#4-large-steps-and-bounded-survivors).
Infinite aggregate weight on bounded correct margins alone
permits contacts at arbitrarily small fractions of the record.

## 1. Moving through a run of correct labels

Suppose (1) fails from some time on. Use only this tail.
A step is pure when all active labels have the sign of $a$.
It is adverse otherwise. On pure steps $A$ increases, the
readout sign is unchanged and **every signed gate** increases.
An infinite pure tail is impossible: unbounded readout
forces infinite hidden coefficient mass, since finite mass
would bound the hidden vector, the residual sum (the readout
is bounded below) and thus the readout. Infinite mass opens
both labels.

Start a finite pure run at a vertex with record $P_{\rm in}$.
Let $F$ be the magnitude at the endpoint (before the first
adverse step in a maximal such run). Write
\[
 b_{ik}=\eta A_k\beta_{i,k}{\bf1}_{U_{i,k}>0},\qquad
                         V=\sum_{k,i} b_{ik}.
\]
A correct gate with margin above $M$ has $\beta_i\le d$.
On a correct contact of smaller or equal margin we have
$A_k<cP_k$. Thus $b_{ik}\le\eta\max(dF,cP_{\rm in})$.
At each use of input $i$ its old gate height is at least
the sum of its preceding uses $b_{il}$ on the run, by positivity
of inner products and persistence after activation. Summing
the square identities for the accumulated masses gives
\[
 V^2/L^2\le
  2\sum_{k,i}b_{ik}z_{i,k}+\sum_{k,i}b_{ik}^2
  \le F^2+\eta\max(dF,cP_{\rm in}) V.
\]
Here $2\sum_i b_{ik}z_{i,k}=2\eta a_k g_k\le\Delta(A_k^2)$.
Each signed gate therefore increases by at most
\[
  B^2 V\le B^2 L F+B^2 L^2\eta\max(dF,cP_{\rm in}).
\]
In particular if $P_{\rm in}\le\max(D A,F)$ for a scale
$A\ge1$, then the increase is at most
\[
                           \eta\omega_*(2F+A)/64.              \tag{2}
\]
This also controls an initially inactive input.

## 2. Two possibilities at an adverse step

Mark an adverse pre-step with $A\ge\sqrt\eta$ and $P\le D A$.
There is such a step on the tail: take a new readout record
above $\sqrt\eta$ and, if pure, advance to the first adverse
pre-step, still at a record. At a mark, (1) fails, so the total
active correct residual mass is at most $d$. The wrong mass
is at least $\omega_*/2$. Every signed gate drops by at least
\[
                \eta A(\omega_*/2-B^2d)\ge3\eta\omega_* A/8. \tag{3}
\]
Write $W$ for the maximum height among the active wrong
inputs and $s=\operatorname{sign}(a)$.

* If $W\ge\eta\omega_* A/8$, then
  \[
     s a'\le A+\eta/A-\eta\omega_* W/2\le -2A .
  \]
  The correct part uses $t/(1+e^t)\le1$. The last inequality
  uses $A^2\ge\eta$ and $\eta^2\omega_*^2/16\ge4$.
  Advance from this next vertex through any pure run to
  the next adverse pre-step. Its magnitude $F\ge2A$ and
  its record is at most $\max(D A,F)$. This is a new mark.

* If $W<\eta\omega_* A/8$, then $A'\le A+\eta/A+\eta W
  \le D A$, and **all** inputs of label $-s$ now have
  signed gates at most $-\eta\omega_* A/4$ by (3).
  If the new sign is $-s$, only wrong gates are active.
  Every such update decreases all signed gates and decreases
  the magnitude while the sign stays $-s$. It cannot do so
  forever since we have survival and unbounded readout.
  The first return of the sign to $s$ may overshoot by an
  arbitrary amount. This vertex starts a pure run, just as
  the immediate successor does if there was no sign change.
  In either case the entire label $-s$ still lies at or below
  $-\eta\omega_* A/4$. At the first subsequent adverse
  pre-step, write $F$ for the magnitude. The record upon
  entering the pure run is at most $\max(D A,F)$, since a
  return overshoot is included in $F$. By (2),
  \[
        \eta\omega_* A/4 < \eta\omega_*(2F+A)/64.
  \]
  Thus $F> 15A/2$. This is again a mark.

In **both** cases the intervening pure run adds at most
$\eta\omega_*(2F+A)/64$ to each signed gate, by (2).
An empty run adds zero. The intervening wrong-only steps
in the second case only lower the gates.

## 3. Why the marks cannot continue

Write $t_j$ for the recursively selected mark times of §2 and $A_j=A_{t_j}$
in this paragraph. We have shown $A_{j+1}\ge2A_j$.
A comparison of $Z$ at the marks themselves would leave
the term depending on $A_{j+1}$ unpaid. Instead use vertices
**immediately after** the marked updates. For every input,
\[
 U_{i,t_{j+1}+1}-U_{i,t_j+1}
 \le \eta\omega_*\left((2A_{j+1}+A_j)/64-3A_{j+1}/8\right)
 \le -\eta\omega_* A_{j+1}/4.
\]
After finitely many marks all gates are negative, a
contradiction. This proves (1).

## 4. Contacts cannot skip arbitrarily many scales

There is in fact $K>1$ depending only on the data and step,
such that for every
$R>1+\|u_0\|+A_0+\sqrt\eta$, on any live zero-free prefix
reaching readout magnitude $K R$, (1) occurs between the
first hits of $R$ and $K R$, inclusive. At that contact
$R\le P_k\le C K R$, where $C$ depends only on the data
and step. Here zero-free refers to the readout.

First, the record estimate and the
[small-height displacement bound](POLYNOMIAL-CAP-DRIFT.md#1-displacement-from-small-active-heights)
give $\|u_k\|\le C(\|u_0\|+P_k)$: every input used has old
height at most $C(1+Z_0+P_k)$ and the absolute signed
value at the next vertex adds at most $B^2\eta P_k$.
One step multiplies the joint norm by at most $1+\eta B$.
This controls each first-hit overshoot, including the
one at $R$, and gives the claimed upper estimate at $K R$.

Two elementary finite-run bounds are useful. Starting with
joint norm at most $S$, any of the following runs, including
its endpoint, has joint norm at most $C S$, independently
of its length.

* While only wrong inputs are active and the sign stays
  unchanged until possibly the endpoint, the magnitude
  decreases before a possible last reversal. All gates
  decrease and survival bounds $\sum\eta A_k R_k$ by the
  initial $Z\le BS$ (here $R_k$ denotes the residual mass).
  Any reversal overshoot is at most $\eta B S$.
* On pure steps, omit the last update initially. At the
  remaining endpoint every wrong input is still closed,
  so $V\le B S$ by positivity of inner products. Thus all
  heights are at most $C S$ and $\max\Delta A\le C S$.
  If the magnitude there is $F$,
  \[
      F^2\le S^2+2(\max Z)V+(\max\Delta A)(F-A_{\rm in}).
  \]
  This gives $F\le C S$. Include the last update by the
  one-step bound. Empty runs need no estimate.

Suppose (1) fails throughout the first-hit interval. Starting
at the first hit of $R$, use the recursive construction of
marks, stopping before any update beyond the interval. The
first mark, if reached, has norm $O(R)$ by the pure-run
bound. All marks whose **updates** are included have magnitude
$O(R)$ by §3: the post-first-mark height is $O(R)$, and a
gate positive after the final included mark has paid all
the subsequent drops. Because $P\le D A$ at marks, the
record and joint norm at each such pre-step are $O(R)$
with a uniform constant. Advance from the last included
mark by one update and at most one wrong-only run and
one pure run to cover the unfinished portion, including
a possible terminal mark without its update. Both run
bounds apply to truncations. If no marked update is
included only the initial pure run is needed. This gives
an $O(R)$ bound at the final vertex with no dependence on
the number of marks or on $K$. Choose $K$ larger than
that constant, a contradiction.

In particular along an unbounded survivor the normalized
gate $U_i/\sqrt{\|u\|^2+a^2}$ is positive and $O(R^{-2})$
at a selected return in every such scale interval. At those
returns $\|u\|+A=O(R)$ and $A\ge cR$. This is a deterministic
localization. An estimate for the probability of repeated
returns under the iterated maps is still needed.

## 5. Checks

An independent AI review found no material gap in §§1–3.
Run `python -B verify_o8_record_contacts.py`. It checks
the rational inequalities at four lengths and four diversities,
including the exact reversal threshold, 48 deep closures,
48 forced reversals, 64 post-mark comparisons and 48 abstract
pure-run sums. These are checks on estimates, not logistic
trajectory simulations or a formal verification of the proof.
