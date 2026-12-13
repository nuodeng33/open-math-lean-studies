# O8 — two mixed ties on the persistent ray $(135,-7,-10)$

Fix $L\ge17$ and $0<\varepsilon\le1$. Work on a one-live
tail under the endpoint and alternation hypotheses of
[the single-tie equations](SINGLE-TIE-AND-PERSISTENT-RAY.md#1-local-equations).

**Theorem.** For all sufficiently small fixed positive steps,
the basin of infinitely reversing trajectories converging to
$(0,u_*)$ with $u_*$ a positive multiple of $(135,-7,-10)$
is null under absolutely continuous initialization.
The step bound can depend on $L,\varepsilon$ and is uniform
in the multiple. This also applies after a finite reset
to one survivor. There is no assertion about the probability
of convergence to other rays.

## 1. Projections

Orient by replacing the readout and all labels by their
negatives. Write $a$ for this oriented readout and $y_i$
for the oriented labels. The ties are
\[
            X=(1,15,3),\qquad Y=(1,5,10)
\]
with oriented labels positive and negative respectively.
Indeed $7p+10c=135$ requires $c=3\bmod 7$.
The strict set has $1\le c\le13$,
$0\le p\le\lfloor(134-10c)/7\rfloor$, $p\ne c$. Its
largest position is $17$, so the set stays fixed in
the stated range. There are no active or tied top-row
inputs. Write $\sigma=\varepsilon/(2L^2)$, $U=X\cdot u$,
$V=Y\cdot u$, and let the status $ij$ denote respectively
the strict bits of $U,V$.

In units of $\sigma$ the signed strict half-gradient
is $(7,455,-224)=42X-35Y$. This follows by summing
$(1,p,c)$ over $p>c$ and subtracting the sum over
$p<c$ on the strict set above. Thus with
$H(u)=\tfrac12\sum_i\omega_i y_i[u\cdot x_i]_+$,
on a tail we have
\[
 H(u)=\sigma k_{ij}\cdot u,\qquad
              k_{ij}=(42+i)X-(35+j)Y .
\]
The projections $D_{ij}=X\cdot k_{ij}$,
$E_{ij}=Y\cdot k_{ij}$ are

| Status | $D_{ij}$ | $E_{ij}$ |
|---|---:|---:|
| $00$ | 6160 | 42 |
| $01$ | 6054 | $-84$ |
| $10$ | 6395 | 148 |
| $11$ | 6289 | 22 |

All pairwise inner products of the $k_{ij}$ are positive.
The negative entry $E_{01}$ prevents direct application
of [the positive-projection theorem](MIXED-DOUBLE-POSITIVE-PROJECTIONS.md).
Here it will exclude the middle status $01$.

Use finite-time absolute continuity and
[alternation and fast-limit exclusion](ALTERNATION-AND-NULL-FAST-LIMITS.md)
to discard the null exceptions. The readouts alternate
strictly with no finite gate ties. Write
\[
 Q=\tfrac{\eta}{4}\sum_i\omega_i[u_*\cdot x_i]_+^2,\qquad
        q=Q-1\in[q_*,1),\quad
        q_* =1/(256L^2),\quad\kappa=1-q .
\]
A positive start $P$ and negative middle $-N$ form a
pair, followed by $P_+$. At a step $k$ use the exact
relations
\[
 a'=-q_k a+\eta H(u),\qquad
 u'=u+\eta a\sigma k_{ij}-\eta a^2 v_k,\qquad q_k\to q .      \tag{1}
\]
Here $v_k$ is a bounded nonnegative linear combination
of the inputs on the trajectory tail, by integrating
the logistic derivative from zero readout to the actual
one. In particular the last correction in each gate
increment is nonpositive, for both readout signs.
Writing $r=N/P$ and $t=P_+/N$, the scalar equations are
\[
 r=q_{\rm start}-\eta H_{\rm start}/P,\qquad
 t=q_{\rm mid}+\eta H_{\rm mid}/N .                            \tag{2}
\]
These ratios and reciprocals are bounded on a late
tail of each trajectory. For $q$ a fixed distance below
one they differ from $q$ by $O(\eta^2)+o(1)$ by
[the ratio estimate](SINGLE-TIE-AND-PERSISTENT-RAY.md#ratios-of-successive-amplitudes).
Here $o(1)$ is in time for a fixed trajectory and the
$O(\eta^2)$ constant is uniform for the prescribed gap.

## 2. Positive starts have $X$ off

Suppose $U>0$ at a late positive start. It stays
positive at the middle as $D_{1j}>0$. The middle
$Y$ bit $j'$ satisfies $j'\ge j$ since $E_{11}>0$.
Whenever $r\le1-\delta$ for a fixed $\delta>0$, the
increment to the next positive start is
\[
       \eta\sigma[(P-N)k_{1j}+N(j'-j)Y]+O(P^2).
\]
This strictly increases both gates for late starts.
It also strictly increases $H$, by testing on the
segment joining the two starts, whose possible
gradients are $\sigma k_{10},\sigma k_{11}$.
Both have positive inner products with $k_{1j}$ and $Y$.
In particular $U>0,H\ge0$ cannot occur on a late
positive start. It would give $r\le1-\kappa/2$ by
(2), and these inequalities would persist, impossible
since $U\to0$.

Put $d_0=6160/6289<1$ and fix
$0<\chi<(1-d_0)/4$. For $q\le1-\chi$, the ratio
estimate gives $r\le1-\chi/2$ on a late tail at
sufficiently small steps. Thus $U>0$ at any such
start already forces perpetual increase. For
$q>1-\chi$, an entry from $U<0$ to $U_+>0$ requires
$U_{\rm mid}>0$ because every $D$ is positive.
By (1) the entry requires $r<d_0$ since the first
projection is at most 6160 and the middle projection
at least 6289. Therefore $\eta H_{\rm start}>2\chi P$
on such a late entry. Lipschitz continuity of $H$
and the actual hidden increments give
$\eta|H_+-H_{\rm start}|\le C\eta^2(P+N)$ with a data
constant. For small steps this implies $H_+>0$,
already excluded. Thus there are no late entries.

If $U>0$ forever at starts, $H<0$ forces $V>0$
at each such start. Both gates remain positive at
the middle. The mask is then constant and its basin
is null by the
[fixed-mask argument](ZERO-DIVERSITY-FINITE-DECISION.md).
It suffices to take $U<0$ at every late start.

## 3. The middle states

**An off $Y$ at a middle stays off at the next middle.**
Indeed the intervening start is $00$, since the
negative step from $00$ or $10$ strictly decreases
$V$. For a $00$ middle the two steps give
\[
 V_{\rm next\ mid}\le V_{\rm mid}
                        +42\eta\sigma(P_+-N).
\]
By (2), $P_+-N\le\eta H_{\rm mid}\le
35\eta\sigma|V_{\rm mid}|$. Taking
$42\cdot35\eta^2\sigma^2<1$ proves persistence.
For a $10$ middle, an opening at the next middle
would require
\[
 t>148/42,\qquad |V_{\rm mid}|<42\eta\sigma P_+ .
\]
Since $U_+<0$, the same negative step gives
$U_{\rm mid}\le\eta N(6395\sigma+o(1))$.
The middle formula in (2) then yields
\[
 t\le q_{\rm mid}+
       \eta^2\sigma^2[43(6395+o(1))+35\cdot42\,t],
\]
impossible with that lower bound at small steps.
If $Y$ remains off, it is off also at all subsequent
starts. The only possible recurring gate is $X$,
with same strict slopes and independent gradients
$k_{00},k_{10}$. This is a null branch by
[the single recurring gate argument](SINGLE-TIE-AND-PERSISTENT-RAY.md#2-one-recurring-gate-with-slopes-of-the-same-sign)
and its fixed or period-two nullity conclusion.

**A $01$ middle is impossible on a late tail.**
There $H_{\rm mid}=\sigma(42 U_{\rm mid}-36 V_{\rm mid})<0$,
so $t\le1-\kappa/2$ by (2). The negative step makes
$U$ more negative and $V$ more positive, since
$D_{01}>0>E_{01}$ and the quadratic errors are $O(N^2)$.
The next positive start is therefore $01$. Between these
middles the changes of $(U,V)$ are
\[
        \eta\sigma(P_+-N)(6054,-84)+O(N^2).
\]
The signs are strictly negative and positive respectively
on a late tail. Thus the next middle would again be $01$
and the argument would repeat, contradicting convergence
to $(0,0)$ in the two gate coordinates.

We have reduced to just the pair words
\[
                           (00,11),\qquad (01,11).             \tag{3}
\]

## 4. A forbidden change and the volume bound

At every remaining start $V_{\rm mid}>0$ implies
$V_{\rm start}>-42\eta\sigma P$. Since $U<0$,
$H_{\rm start}\le35\cdot42\,\eta\sigma^2 P$. Consequently
$r\ge q_{\rm start}-35\cdot42\,\eta^2\sigma^2$.
At either pair the increment in $U$ is at most
$\eta\sigma P(6160-6289r)$. If
$q>d_0+35\cdot42\,\eta^2\sigma^2$, this would be
strictly negative on a tail, impossible since $U<0$
and $U\to0$. Thus for small steps
\[
                         q_*\le q\le(1+d_0)/2<1 .
\]
For $q\ge4/5$ the ratio estimate now gives $r,t>3/4$
on a late tail at sufficiently small steps. A $00$
start followed by an $11$ middle gives
$V_+\le42\eta\sigma P$, since the middle step decreases
$V$. But a $01$ start must have $V>84\eta\sigma P$
to keep $Y$ positive at the middle. As
$84 P_+>84(3/4)^2 P>42P$, a $00$ start cannot be
followed by a $01$ start. Thus (3) is eventually a
constant pair word. Its two gradients are independent
in either case, with determinants $-7,36$ respectively
in the coefficient basis $X,Y$. Apply
[the period-two nullity argument](SINGLE-TIE-AND-PERSISTENT-RAY.md#why-period-one-or-two-suffices).

For $q\le4/5$ we have $2q^4\le512/625<1$. For
each $q$ in $[q_*,4/5]$ choose $0<b<q<d<1$ close
enough that $2d^6<b^2$. On a neighborhood of that
$q$ and for sufficiently small steps, the single-step
ratios are below $d$ on a late tail. The absolute
determinants of the mask extensions at the endpoint
exceed $b$, since they are
$q_{\rm actual}+\eta^2\sigma^2\|k_{ij}\|^2$
for the actual limiting parameter $q_{\rm actual}$.
A finite subcover makes the step bound uniform.

Localize the late tail to a bounded ball where each
extension is injective with determinant magnitude at
least $b$, using the inverse function theorem. After
$n$ pairs the terminal readout is $O(d^{2n})$.
The terminal hidden vector is within $O(d^{2n})$
of the limiting line by summation to the limit.
These bounds are uniform on that ball once the
entire remaining tail has the ratio bound. Thus
terminal volume is $O(d^{6n})$. By (3) there are
at most $2^n$ pair words. Pulling back each word
costs at most $b^{-2n}$ in volume. The resulting bound
tends to zero. Countably many balls and tail starts
suffice. Finite-time absolute continuity proves the
claim, including after a finite one-survivor reset.

## 5. Finite verification

Run `python -B verify_o8_persistent_mixed_135.py`. The replay
checks the strict set and both ties at lengths 17 through
100, including 336 mask projections and 1,344 gradient
inner products. It checks the sign comparisons in §§2–3,
the two final determinants, the forbidden change and
801 rational instances of the volume margin. These are
finite algebra checks. Uniformity in length of the grid
formulas and nullity on an infinite tail follow from
the arguments above.
