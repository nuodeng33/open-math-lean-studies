# O8 — a necessary exclusive height and a gradient test

Use the [hinge estimate at a readout axis](HINGE-COST-AT-THE-AXIS.md)
with two infinitely reversing training survivors, positive
diversity, $L\ge4$ and no finite-time readout zeros.
Fix $K,T\ge1$, $0<\rho<\omega_*/4$ and $\xi>0$.
Use its notation, with larger readout row $j$, smaller
row $l$, $A=\|a\|$, $g=\Delta a/\eta$ and
\[
     z^-=\max(\{z_{li}:m_i<0\}\cup\{0\}),\qquad
     \mathcal E=\sum_i\omega_i[-m_i]_+.
\]

**Theorem.** There exist fixed $\delta>0$, $D_g<\infty$,
$M_0,C$ and a positive upper step bound such that, at any
sufficiently small fixed step and on every horizon,
\[
 \begin{split}
   \max_{k\le n}N_k^2+\sum_{k<n}S_k
       &\le C_{\rm init}+C\eta^2\sum_{k<n}
                                  \mathcal E_k\mathbf1_{\mathcal Y_k},\\
 \mathcal Y=\{A\ge M_0,\ Z_->K A,\quad
       &W_j>\gamma|a_j|,\quad \max(W_1,W_2)>T A,\\
       &V<\rho,\quad 0<\mathcal E\le\xi A^2,\quad
            z^->\delta A,\quad \|g\|^2<D_g\mathcal E\}.         \tag{1}
 \end{split}
\]
In particular, the low-coverage exclusive mistakes of
arbitrarily small height relative to $A$ can be omitted
below a **fixed** positive threshold. The constants
depend on the data and the initial cutoffs. We do not
assert an arbitrarily large choice of $\delta$ or an
arbitrarily small choice of $D_g$. The convergence
consequence is the same as in the hinge estimate.

## 1. Small heights cost little on the modified clock

First omit the last gradient test. On the stretches
with neither mark nor a shallow dominant state used by
[the hinge proof](HINGE-COST-AT-THE-AXIS.md#1-where-the-replacement-is-needed)
keep its definition of special steps and of the clock
$\eta p$. In particular a special step still separates
all weak-exclusive active inputs, **whether or not**
$z^->\delta A$. Use $cM\le A\le DM$ for fixed $0<c<1<D$
and $E=\mathcal E/M^2$. On every omitted special step,
\[
     E\le |r_l|z^-/M\le D\delta |r_l|,\qquad
                          p\ge |r_l|\omega_*/2 ,
\]
where $r=a/M$. The lower bound uses a negative-margin
input active only in the weak row. The first inequality
uses the same exclusivity for **all** negative margins.
Therefore on every subinterval
\[
      \sum_{\text{omitted special}}\eta E
                 \le (2D\delta/\omega_*)\,\sum\eta p .         \tag{2}
\]
This bounds ordinary-time hinge work in terms of the
modified duration even if the latter is very short
relative to ordinary time.

The following two uses of (2) are different.

* For a **uniform finite cost**, fix a common restart
  threshold $e_*>0$ from the [hinge proof](HINGE-COST-AT-THE-AXIS.md#4-returning-to-the-original-estimates).
  On a clock piece of duration at most two it suffices
  that the normalized budget excluding the omitted
  terms be below $e_*^2/2$ and
  $\delta\le\omega_*e_*^2/(8D)$. This restores its
  full hypothesis (2) on that piece. The original
  telescoping bound before the first small hinge
  needs only the squared readout increments. Thus
  on the stretch the clock duration is uniformly
  bounded, say by $C_{c,D}$, and the total squared
  hidden cost is $O(\eta M^2)$.
* For the **vanishing loss at a late start** consider
  sequences with $\eta\to0$, $M\to\infty$, normalized
  reduced budget tending to zero and **also**
  $\delta\to0$. The preceding uniform duration bound
  and (2) restore a vanishing full normalized budget
  on the entire stretch. Use the original late-window
  assertion and its small initial anchor. The normalized
  squared radius can then lose at most $o(1)$, exactly
  as in the [restart argument](HEIGHT-WEIGHTED-CLOCK.md#5-restarting-and-summing-the-estimate).

The second item does not claim a vanishing loss along
every sequence with one fixed positive $\delta$.

## 2. Fixing the threshold and removing large gradients

Use the budget on high portions
\[
     Q=\|\Delta a\|^2+\eta\mathcal E\mathbf1_{\mathcal X^0,\ z^->\delta A},
\]
where $\mathcal X^0$ is the event of (1) before the
two new tests, dropping the low cutoff. In the
[finite-band and chain arguments](TWO-WRONG-HEIGHTS.md#3-a-band-estimate-with-the-new-budget)
allow $\delta$ to tend to zero with all the other
contradiction parameters. The preceding two conclusions
give precisely the required clock inputs. The remaining
estimates, including the control of discrepancies on
the lower intervening intervals, use the squared readout
increments, or the total squared increments there.
These have not been weakened.

To see the quantifier order, the constants bounding
the number of large excursions in a good chain and
the lower requirements on the factor $F$ in
[the chain count](TWO-WRONG-HEIGHTS.md#43-counting-later-large-excursions)
come from the projection and signed estimates, independently
of $\delta$. Fix $F$ large enough for the geometric
absorption and then the finite chain length and band
ranges used there. If uniform thresholds for these
finitely many estimates failed, one could choose the
omission parameter at most $1/n$, the relative budget
threshold at most $1/n$, the upper step at most $1/n$
and the lower scale at least $n$ with a violation for
each $n$. After subselection the corresponding proof
would use the two sequential estimates of §1, a
contradiction. Thus one common positive $\delta$ can
be fixed before summing the levels. The entering-step
allowance below cutoff is at most $\xi\eta M_0^2$.
This gives (1) without its gradient test, with a fixed
right-side coefficient $C'$.

Now take $D_g\ge\max(1,2C')$. On terms with
$\|g\|^2\ge D_g\mathcal E$,
\[
                    C'\eta^2\mathcal E
                         \le \|\Delta a\|^2/2\le S/2 .
\]
Absorb these terms and enlarge the remaining constants
by at most two. This proves (1).

## 3. What a small weak readout must do

On $\mathcal Y$ put $b=|a_l|>0$. The
[opposite-sign and collinearity restrictions](HIGH-CANCELLATION.md#4-structure-at-every-remaining-charged-state)
still apply. In particular
\[
       \omega_* b z^-\le\mathcal E\le b z^-,
            \qquad b Z_l>\gamma A^2/2 .
\]
At least one of the following must hold:
\[
 \begin{array}{ll}
 \text{(i)}& b/A\ \ge\ \delta\omega_*^2/(16D_g),\\
 \text{(ii)}& bA\ \le\ 8/(e\omega_*\delta),\\
 \text{(iii)}&
 \displaystyle\sum_{z_{ji}>0,\ z_{li}>0,\ y_i a_l>0}
                      \beta_i z_{li}\ \ge\ \omega_* z^-/8 .
 \end{array}                                                   \tag{3}
\]
In (ii) one has $Z_l>(\gamma e\omega_*\delta/16)A^3$.
In (iii) a shared input of wrong label for $j$ has
$z_{li}\ge\omega_* z^-/(16\rho)$, since the shared
residual is at most $R_j\le2\rho R\le2\rho$.

Indeed if (i) fails then
$|g_l|<\sqrt{D_g b z^-}\le\omega_* z^-/4$.
The negative-margin input realizing $z^-$ contributes
at least $\omega_* z^-/2$ against the weak sign in
the readout derivative. Hence the total contribution
supporting that sign is at least $\omega_* z^-/4$.
From exclusive correct inputs it is at most $1/(e b)$,
by the exponential logistic tail and the weight sum.
If (ii) fails this is at most $\omega_* z^-/8$,
forcing (iii).

This separates an extremely small weak readout from
a transfer through shared activations. The constants
in (i) depend on the earlier choices. In particular
one cannot make (i) disappear by reducing $\rho$
afterward without revisiting those constants. None
of the three alternatives has been excluded in general.

## 4. Checking one step ahead

One may further restrict (1) to terms for which
\[
              \|g_k\|^2+\|g_{k+1}\|^2<D'_g\mathcal E_k .      \tag{4}
\]
Take $D'_g$ greater than four times the coefficient in
(1). Failure of (4) at a pre-step other than the last
is paid for by at most one quarter of $S_k+S_{k+1}$.
Each squared increment is used at most twice. At the
last pre-step the possible additional cost is at most
$C\xi\eta^2\max_{i\le n}N_i^2$. Absorb it on the left
by decreasing the upper step bound. The enlargement
of the coefficient and changes to the step bound do
not alter the fixed definitions of $\mathcal Y$ or
$D'_g$. This estimate uses the true gradient after a
simultaneous step, including any new active set.

Independent AI review checked the two uses of the
clock, the threshold order and both gradient absorptions.
The next-step test can be strictly stronger even when
both instantaneous gradients vanish. The separate
example in [one-step balance](ONE-STEP-BALANCE.md) gives that calculation.
