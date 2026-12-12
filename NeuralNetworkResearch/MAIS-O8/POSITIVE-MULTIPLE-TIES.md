# O8 — eliminating a fan of positive training ties

We use the [one-live alternation theorem](ALTERNATION-AND-NULL-FAST-LIMITS.md)
for fixed positive diversity at width one, or after resetting time
to a tail with only one train-live unit. A mask here records **only** the status
of inputs tied at a proposed limit. Other inputs keep their limiting
strict signs on a tail. The result is useful when several gates can
switch together.

## 1. Statement and geometry

Suppose an infinitely reversing unit converges to $(0,u_*)$ off the
previous null sets. We have $u_*\ne0$, a nonempty strict active set
$J$, $H(u_*)=0$ for
$H(u)=\tfrac12\sum_j\omega_j y_j[u\cdot x_j]_+$, and strict
alternation. Put $B=2L+1$. Assume the nonempty set $F$ of tied
training inputs consists of positive labels. For $S\subset F$
(including $F$ itself) put
\[
 h_0=\tfrac12\sum_{j\in J}\omega_j y_j x_j,\qquad
 h_S=h_0+\tfrac12\sum_{j\in S}\omega_j x_j .
\]
All these vectors and the tied inputs lie in the plane perpendicular
to $u_*$. Write $e=h_0/\|h_0\|$, and let $v$ be a unit vector in
this plane perpendicular to $e$. Assume that the orientation can
be chosen such that
\[
 e\cdot x_j>0,\qquad v\cdot x_j>0,\qquad
 \frac{v\cdot h_S}{e\cdot h_S}<\rho_*=
       \min_{j\in F}\frac{v\cdot x_j}{e\cdot x_j}
 \qquad(j\in F,\ S\subset F).                           \tag{1}
\]
Thus $x_j\cdot h_S>0$ for every tie and mask. Equivalently, with
the indicated orientation, all gradients lie strictly to the same
side of all tied rays. Only the inequalities in (1) are needed.

**Theorem.** For sufficiently small fixed positive steps the basin
of these infinitely reversing limits is null under any absolutely
continuous initialization. The restrictions below can be made
uniform over finitely many possible sets $J,F$ at fixed data.

For $L=4$ this removes eight of the nine exceptions in
[the length-four proof](LENGTH-FOUR-NEAR-CRITICAL.md):
\[
 4/27,\ 2/11,\ 6/29,\ 8/35,\ 16/45,\ 12/29,\ 24/53,\ 9/19.
\]
In particular it covers the three simultaneous ties at $2/11$.
The mixed signs at $4/11$ are outside this theorem.

## 2. A scalar controlling runs with every tied gate off

Put $Q=Q_\infty$, $r=Q-1$, $\kappa=1-r>0$, and $c_0=\eta^2\|h_0\|^2$.
On the alternating tail the magnitudes $a_i^{\rm abs}=|a_i|=:A_i$
have consecutive ratios bounded above and away from zero. Indeed
the earlier [curvature recurrence](REVERSAL-CURVATURE-WINDOW.md)
gives
\[
 A_{i+2}=(r_i+\delta_i) A_i-(1-r_{i+1}) A_{i+1},
 \qquad r_i\to r,\quad
 \delta_i=\eta\{H(u_{i+1})-H(u_i)\}/a_i .
\]
Both coefficients before the indicated subtraction are bounded below
by positive constants, by the alternation bounds. First bound
$A_{i+1}/A_i$ from above using positivity of $A_{i+2}$, then bound
it from below by dividing by $A_{i+1}$. On a step from $S_i$,
\[
 u_{i+1}-u_i=\eta a_i h_{S_i}+O(A_i^2),\qquad
 \delta_i=\eta^2 \bar h_i\cdot h_{S_i}+o(1)
\]
where $\bar h_i$ averages the piecewise-linear gradients along the
step. The average is a convex combination of the $h_S$. Thus
$\delta_i\ge c_0-o(1)$ with a fixed strict margin when $S_i\ne
\varnothing$, by (1) and positive input products. If both ends have
all tied gates off then $\delta_i=c_0+o(1)$.

Write $W_i=A_{i+1}+(1+\kappa)A_i$. It satisfies
\[
 W_{i+1}-W_i=(\delta_i-2\kappa)A_i+o(A_i).
\]
The case $c_0>2\kappa$ is impossible, since $W_i\to0$.
If $c_0=2\kappa$, $\liminf W_{i+1}/W_i\ge1$, with a strict
positive gap on steps starting with any tied input active. Taking
logs shows these steps have zero upper density. At the limit the
absolute Jacobian determinant in each smooth extension is
$r+\eta^2\|h_S\|^2\ge 1+\kappa$. Each of finitely many extensions
is injective and expands volume by at least a common factor $b>1$
on a sufficiently small ball. For any $\delta<1/2$ and $n$ steps,
the number of words with at most $\delta n$ nonempty symbols is at
most
\[
 \exp(n[-\delta\log\delta-(1-\delta)\log(1-\delta)
                      +\delta |F|\log 2]).
\]
Choose $\delta>0$ so this base is below $b$. Change variables on
each word for trajectories staying in the ball. Their initial
volume is bounded by the ball volume times $b^{-n}$ per word.
Let $n$ tend to infinity and use countably many balls, tail times
and density thresholds as in the neutral case of the length-four
proof. The result is a null set.

Hence take $c_0<2\kappa$. During any consecutive run of all-off
states (meaning the tied inputs only), each step whose two endpoints
belong to the run satisfies $W_{i+1}\le\lambda W_i$ for a common
$\lambda<1$ sufficiently late. In particular on *any prefix* of
a run starting at $i$,
\[
 \sum_{\text{prefix}} A_j^2\le C A_i^2.                 \tag{2}
\]
This follows by geometric summation since $W_i/A_i$ is bounded.
Unlike an estimate involving the final amplitude, (2) controls the
error before the next change of mask is known.

## 3. A barrier at positive starts forces full activation at negative starts

Group a positive step of amplitude $A$ and the next negative step
of magnitude $C$. Denote states by $u,u',u_+$, masks at the first
two by $S,T$, and put $p=e\cdot u$, $t=v\cdot u$. In particular
the gate at $x_j$ has the sign of $p+\rho_j t$, where
$\rho_j=(v\cdot x_j)/(e\cdot x_j)$. We have $S\subset T$ since
the positive step increases all tied gates. Also
\[
 d=A-C=\kappa A+\eta H(u)+o(A),\quad
 u_+-u=\eta\{d h_S-C(h_T-h_S)\}+O(A^2).                 \tag{3}
\]
The error is uniform on a late tail by the ratio bounds above. Use
the function
\[
 \Phi(u)=-t+\rho_*[p]_+=\max\{-v\cdot u,\,l\cdot u\},
 \qquad l=\rho_* e-v.
\]
By (1), $l\cdot h_S>0$ for every mask and $l\cdot x_j\le0$
for every tied input.

We claim $\Phi(u)\le K A^2$ at all sufficiently late positive
starts for a trajectory-dependent constant $K$. Consider a pair
beginning with $\Phi(u)>0$.

* If $p\ge0$, then $H(u)=\|h_0\|p+
  \tfrac12\sum_{j\in F}\omega_j[x_j\cdot u]_+\ge0$. Thus
  $d\ge\kappa A/2$ on a late tail. Test (3) against $l$, the
  maximizing functional at the start. It gives
  $\Phi(u_+)-\Phi(u)\ge b_1 A$ for some $b_1>0$.
* If $p<0$, then $t<0$ and $S$ is empty. Testing against $-v$
  gives the same strict increase, with possibly smaller $b_1$,
  whenever $T$ is nonempty, since $C/A$ is bounded below.
  If $T$ is empty the decrease is at worst $O(A^2)$.

The last type of pair contributes total possible decrease at most
$K A^2$ over any consecutive string of such pairs beginning with
amplitude $A$, by (2). This includes the change to the state just
after the last pair, as its two pre-step amplitudes are in the run.
If $\Phi>K A^2$ at a sufficiently late start, it stays strictly
positive while waiting for a strict-increase pair. After any such
increase, $b_1 A$ exceeds $K A_+^2$ by the bounded ratios and
$A\to0$. More precisely the net gain from one strict-increase start
to the next is at least $b_1 A-K A_+^2>0$. If there is no next
increase, the remaining decrease bound leaves a strictly positive
limit. Both alternatives contradict $\Phi(u_*)=0$. This proves the
claim.

Consequently $v\cdot u\ge-K A^2$ and also $v\cdot u'\ge-O(A^2)$,
since $v\cdot h_S\ge0$. If a tied gate is off at a negative start
$u'$, write $p'=e\cdot u'$, $t'=v\cdot u'$. Then
$p'+\rho_j t'\le0$ for some $j$. By (1)
\[
 H(u')=h_T\cdot u'\le (v\cdot h_T-\rho_j e\cdot h_T)t'
             \le O(A^2).
\]
Hence the next positive amplitude satisfies
$A_+=(1-\kappa)C+\eta H(u')+o(C)\le(1-\kappa/2)C$.
As the negative step decreases every tied gate, $S_+\subset T$.
Thus for each tied input the two-step displacement from this
negative start has strictly negative projection:
\[
 x_j\cdot\eta(-C h_T+A_+ h_{S_+})+O(C^2)
       \le -\eta C(\kappa/2)x_j\cdot h_T+O(C^2)<0 .
\]
This propagates the missing gate at every later negative start,
strictly decreasing its negative value although its limit is zero.
We conclude that $T=F$ at every sufficiently late negative start.

## 4. Positive-start masks must stabilize

All following constants use the actual gradients $h_S$ including
their probability factors. For $S\ne F$ put
\[
 \Delta_*=\min_{S\ne F,\ j\in F}
       \frac{x_j\cdot(h_F-h_S)}{x_j\cdot h_F}>0,
 \qquad
 b_*=\min_{h_S\ne h_R}\|h_S-h_R\|>0.
\]
In addition to the earlier bounds impose $4\eta B<\Delta_*/4$ and
$\eta B\|h_F\|< b_*/4$. All these restrictions involve fixed data.

If $\kappa<4\eta B$, an incomplete mask $S$ at a positive start
has $H(u)\le O(A^2)$, just as for an incomplete negative start
in Section 3. Then $C\ge (1-\kappa)A-o(A)$, and the two-step
increment is $\eta(Ah_S-C h_F)+O(A^2)$. Its projection on every
tied input is strictly negative by the bound on $\Delta_*$. A
negative tied gate would decrease perpetually along positive
starts. Thus $S=F$ eventually in this case.

If $\kappa\ge4\eta B$, the
[middle-range estimate](PERIOD-TWO-EXCLUSION.md) gives
$|C-r_i A|\le(\eta B/4)(A+C)$ and $C<A$ on a tail.
Thus $|C/A-r|\le\eta B$ on a sufficiently late tail. For a change
$S\to R$ between consecutive positive starts let $D=h_R-h_S$.
Since tied inputs all have positive label, each changing gate
contributes strictly positively to $D\cdot(u_+-u)$. In particular
$D\ne0$. Equation (3) gives
\[
 D\cdot(h_S-rh_F)\ge -\|D\|(\eta B\|h_F\|+o(1)).
\]
Therefore $\|h_R-rh_F\|^2>\|h_S-rh_F\|^2$ at every late change,
by expanding the square and using $b_*$. There are only finitely
many masks, so changes stop.

For constant $S\ne F$, $h_F-h_S$ is a nonempty positive sum
of tied inputs. Its slope relative to $e,v$ is at least $\rho_*$
while that of $h_S$ is smaller. Thus the two gradients $h_S,h_F$
are independent. Their alternating mask has a null basin by the
[two-step derivative argument](PERIOD-TWO-EXCLUSION.md). The fixed
case $S=F$ has a null basin as well. This proves the theorem.

## 5. Exact data checks

The companion `verify_o8_positive_ties.py` enumerates the relevant
rays by pairs of tied inputs, since any two distinct inputs are
linearly independent. It checks balance, all tied labels and all
mask inequalities in (1) by dot and determinant signs. For the
orientation it takes $v$ parallel to $u_*\times h_0$ or its
negative. The last slope test is equivalent, after those signs,
to testing the oriented determinant of $h_S,x_j$ in the normal
plane. It also checks the smallness conditions without taking
floating-point square roots. The nonzero supporting rays are
irrelevant here since $Q>0$.

The eight parameters still require the persistent double-tie ray
and the single-tie cases. They are covered jointly by the
[middle-range](PERIOD-TWO-EXCLUSION.md) and
[near-critical](LENGTH-FOUR-NEAR-CRITICAL.md) proofs. The new rays
do not change those calculations.
The assumption (1) here concerns only the additional multiple-tie
rays. For eventual fixed readout signs the
[length-four probe verdict](ALL-DIVERSITY-ORIGIN-MASKS.md)
already includes the exceptional parameters. Thus for these eight
values the ordinary width-one limit at sufficiently small fixed
step is again the sum of positive-probe first-death probabilities.

The exact replay tested 80 mask/input pairs on these eight rays.
The sufficient step $2^{-32768}$ passes the combined inequalities
in all eight cases. Independent AI review of the formulas and
finite inequalities found no gap. This is a classical result, not
a formalization of the discrete dynamics.
