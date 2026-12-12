# O8 — radial control through changes of the larger readout and of signs

Use the two-row iteration and notation of
[the one-sided estimate](MIXED-SWITCH-RADIAL.md), at $L\ge4$,
$0<\varepsilon\le1$. The step is fixed. Recall that
$U_{hi}=u_h\cdot x_i$, $z_{hi}=[U_{hi}]_+$, $m_i=y_i a\cdot z_i$,
$\beta_i=\omega_i/(1+\exp m_i)$, $R_h=\sum_{z_{hi}>0}\beta_i$,
$g_h=\sum_i y_i\beta_i z_{hi}$, and
\[
 \Delta a_h=\eta g_h,\qquad
 \Delta u_h=\eta a_h\sum_{z_{hi}>0}y_i\beta_i x_i .
\]
Write $B=2L+1$, $\ell=\min_i\omega_i/(1+e)$ and
\[
\begin{gathered}
 A=\|a\|,\quad q=\|g\|^2,\quad d=\sum_h a_h^2 R_h,\qquad
 r_h^d=\sum_{z_{hi}\ge\gamma |a_h|}\beta_i,\qquad
 e_d=\sum_h a_h^2(r_h^d)^2,\\
 \mathcal D=\eta\sum_{k<n}d_k,\qquad
 \mathcal B=\eta\sum_{k<n}(q_k+e_{d,k}).
\end{gathered}
\]
Assume nonzero readouts at all vertices. A gate counted in
$r_h^d$ is deep. A row is marked at a pre-step if one of its
deep gates has $m_i\le1$, so $a_h^2\le e_d/\ell^2$ there.

## 1. Statement

At the initial vertex require opposite signs and both of the
following properties.

1. On each label there is at least one input with margin above one.
2. On each input with an active gate of the wrong sign the
   margin exceeds one. Here wrong means $y_i a_h<0$.

A mixed switch as in
[§3.1 of the mixed-switch proof](MIXED-SWITCH-INTERVALS.md#31-keeping-the-original-large-margins-apart)
suffices. Indeed both labels occur on the switch row, all its
active margins exceed one, and outside its mask the partner is
off on inputs wrong for that partner by the grid crossing.
The near wrong point used in that crossing is off, hence distinct
from the active nearest-diagonal wrong point.

**Theorem.** There exist data constants $\kappa,C>0$ such that
for $H\ge1$, $M=A_0>0$, on every finite segment with the stated
initial properties and $A\le H$ at every vertex, put
$F_*=H^{14}+H^2\gamma^{-2}$. If
\[
 0<\gamma\le\kappa/H^2,\qquad 0<\eta\le\kappa\gamma,\qquad
                    \mathcal B\le\kappa M^2/F_* ,
                                                                  \tag{1}
\]
then
\[
 \mathcal D\le C H^2(A_n^2+F_*\mathcal B),\qquad
             A_n^2\ge(1-C\gamma^2)M^2-C F_*\mathcal B .        \tag{2}
\]
In particular $A_k\ge M/2$ throughout for sufficiently small
$\kappa$. The hypotheses impose no bounds on the hidden
parameters, the number of changes of signs or masks, or the
identity of the larger readout. Nor is there an assumed budget
on $\mathcal D$. For $\gamma$ a sufficiently small fixed data
multiple of $H^{-2}$ the cost factor $F_*$ is $O(H^{14})$.
The smallness assumption on $\mathcal B$ is essential to this
argument. This is a finite-segment estimate starting at the
specified kind of vertex.

We first prove (2) with
\[
 \Lambda\ge1,\quad S=\Lambda H,\quad
 F=H^2(S^4+\gamma^{-2})
\]
in place of $F_*$ in (1) and (2), and with the extra hypotheses
\[
         A\ge M/3,\qquad
             \mathcal L:=\eta\sum_{k<n} d_k/A_k\le S .         \tag{3}
\]
Constants for this version are independent of $\Lambda$.
Then $\mathcal D\le H S\le S^2$ and every vector readout jump
has norm at most $\sqrt{\eta\mathcal B}$. We can make it
at most $M/1000$, so each ratio $|a_h|/A$ changes by at
most $1/100$ at a step. A row with $|a_h|\ge A/4$ preserves
its sign through the next step.

## 2. A common estimate used before and after cuts

On any interval write $\mathcal B,\mathcal D$ with the sums
restricted to the interval where needed, and let
$\mathcal V=\sum|\Delta(A^2)|$, $w=a\cdot g$. We use intervals
on which a set of pre-steps is excluded. The set can vary
between pieces. The following two inequalities will suffice
with common data constants and $0<c_0<1$.
\[
\begin{split}
 \sum_{\rm excluded}\eta A^2 &\le C F\mathcal B,\\
 \eta\sum w &\ge c_0\eta\sum(p+[-w]_+)
                                -C(F\mathcal B+\gamma\mathcal D),
 \qquad
 p=\mathbf1_{\{\text{not excluded}\}}\sum_{m_i>1}\beta_i m_i .
                                                               \tag{4}
\end{split}
\]
In the applications it is enough to obtain (4) for a whole
interval by summing disjoint pieces. Decreasing $c_0$ is harmless.
For endpoint magnitudes $U,V$ on that interval we claim
\[
\begin{split}
 \mathcal D&\le C H^2(V^2+F\mathcal B),\\
 V^2&\ge (1-C\gamma^2) U^2-C F\mathcal B .                    \tag{5}
\end{split}
\]
These deductions do not require (3).

Indeed put $\mathcal P=\eta\sum p$. Since
$\Delta(A^2)=2\eta w+\eta^2 q$ and
$\mathcal V\le V^2-U^2+4\eta\sum[-w]_+$, (4) gives
\[
 \mathcal P+\mathcal V
 \le C_0(V^2-U^2)+C_1(F\mathcal B+\gamma\mathcal D)            \tag{6}
\]
with fixed positive coefficients. On excluded steps both
squared readouts have already been paid. On all other steps
each marked row costs $C e_d$ and each unmarked row has only
light ($m_i>1$) deep inputs. Thus the sum of
$\eta\sum_h a_h^2 r_h^d$ is at most $C F\mathcal B+H^2\mathcal P$.
The band argument of
[§6 of the one-sided estimate](MIXED-SWITCH-RADIAL.md#6-from-radial-variation-to-both-hidden-rows)
gives
\[
 \mathcal D\le C(F\mathcal B+H^2\mathcal P+\gamma Z),\qquad
 Z\le C(U^2+\mathcal V+\mathcal D+F\mathcal B+H^2\mathcal P),  \tag{7}
\]
where $Z$ is the sum of the squared starting magnitudes
of individual same-sign bands.

Here are the details needed for changing signs in (7).
Use the same half-to-double range, including the exit step.
The first inequality uses the small-functional estimate on
each band, whose pre-step signs agree. A sign exit pays the
starting square by four times the last squared jump. The
next square is then at most the last squared jump. A downward
exit with unchanged sign costs at most one quarter of the
starting square for the next start. For an upward exit with
unchanged sign, let $m$ denote its starting magnitude.
As in the cited argument, charge $m^2$ directly if any jump
is at least $m/100$, or either the variation of $A^2$ or
the sum of $\eta d$ is at least $\mu m^2$ on this band for
a small data constant $\mu$. Otherwise the partner magnitude
is bounded below by a data multiple of $m$ and comparable to
its own start through the first crossing of $5m/3$, since
its starting square is at least $(3-\mu)m^2$. Thus both
signs agree with their respective initial signs on the
tested prefix. A step is admissible if it is not excluded
and the tested row is unmarked. The sum of $\eta |a_h g_h|$
on the remaining steps costs $C F\mathcal B$ over disjoint
bands of that row. Hence either the initial rise to $1.1m$
is paid, or there is an admissible pre-step before that
crossing. Use it as the reference for the late rise from
$4m/3$ to $5m/3$. For opposite signs the comparison in the
cited proof applies verbatim. For equal signs every correct
gate already has margin at least its own readout magnitude
times its height. Thus its deep contribution on admissible
steps costs at most $p$ in this case. The shallow terms
cost $\gamma d$. This gives the upward charge and summing
over starts proves (7).

Combining (6)–(7), absorbing $C H^2\gamma\mathcal D$ and
retaining the signed change gives
\[
 \mathcal D\le C_2 H^2(V^2-U^2)+C_3 H^2 F\mathcal B
                                               +C_3\gamma U^2 .
\]
The positive coefficient $C_2$ after division by the
absorption factor is bounded above and below. Insert this
in $U^2\le V^2+C(F\mathcal B+\gamma\mathcal D)$ from (6)
and divide by $1+C C_2\gamma H^2$. This gives the second
inequality of (5), and then the first.

One simple way to verify (4) pointwise is to allow an arbitrary
step to be excluded when its $A^2$ can be paid, bounding
$|w|\le(A^2+q)/2$. On other steps it suffices that any marked
row have heights at most $C\sqrt F$ and at most one row be
marked. If neither is marked, $w\ge p-\gamma d$.
For a single marked row $l$, its full work costs $C(e_d+q)$,
and its light contribution is at most
$C\sqrt F\, |a_l|\sqrt p$ by Cauchy–Schwarz. The other
row's nonlight terms cost at most $\gamma d$. Thus
$w\ge p/2-C(F e_d+q+\gamma d)$, sufficient for (4).

## 3. Selecting the intervals

Call a row large if $\|u_{h,0}\|>D_0 S$, using the initial
vertex of the entire segment. Here $D_0$ is a sufficiently
large data constant chosen below. By
\[
 \Delta(\|u_h\|^2-a_h^2)=\|\Delta u_h\|^2-\eta^2 g_h^2,\qquad
 \|\Delta u_h\|^2\le B^2\eta^2 d,
\]
throughout the segment a large row has norm at least
$(D_0-2)S$ and any other row has norm at most $(D_0+B+2)S$.
If neither row is large, apply §2 immediately, excluding
steps with both rows marked.

Otherwise set aside a final interval starting at the first
pre-step with equal signs satisfying the applicable test below.
If there is none the interval is empty.

* When both rows are large, every row with $|a_h|\ge\gamma A$
  is unmarked.
* When just one row is large, both rows are unmarked and both
  magnitudes are at least $A/4$.

Section 7 handles this final interval. Until its start, if
both rows are large, equal signs imply
$e_d\ge\ell^2\gamma^2 A^2$. In either case equal signs with
both rows unmarked and both magnitudes at least $A/4$ are
impossible.

Partition the remaining prefix into intervals with a chosen
row $j$, sign $s=\operatorname{sgn}(a_j)$, partner $l$, and
\[
         x=|a_j|\ge A/3,\qquad v=|a_l|\le 3x                  \tag{8}
\]
at all their pre-steps. The sign $s$ stays fixed on each
interval. Start with a largest magnitude. If the chosen ratio
would fall below $1/3$ at a later pre-step of this prefix,
switch the choice earlier, at an opposite-sign pre-step with
both rows unmarked and the old ratio in $[0.45,0.55]$.
Indeed from its last value at least $0.55$ to its first
subsequent value at most $0.45$ before the fall, the steps
with old ratio strictly between the two levels must account
for at least $0.08$ in total ratio variation by the jump
bound. If every one has a marked row, then $e_d\ge c_1 A^2$
there. Their ratio variation is bounded above by
$2\sum\eta\sqrt q/A\le C\mathcal B/M^2$, impossible.
The required pre-step thus exists by the equal-sign test.
Make it the first pre-step of the next interval. Its new
ratio exceeds $0.8$. This advances strictly in time and
the construction terminates on every finite prefix. No
reset is needed at a terminal vertex.

At the first vertex of each interval the signs are opposite.
Suppressing local time subscripts, put
\[
  \mathcal X=\{i:y_i=s,\ U_{ji}\le1/(2H)\},\qquad
               W=\max_{i\in\mathcal X}z_{li}
\]
with empty maximum zero. Keep $\mathcal X$ fixed and update
$W$ with the gates. Initially on this interval
\[
                             W<\gamma v .                     \tag{9}
\]
At the original start this follows from property 2 since
each such input has margin at most $1/2$. At a reset it
follows from $l$ being unmarked. This strict inequality
will avoid paying an initial error for each reset.

We will exclude the steps where $j$ is marked. Their
$A^2$ costs $C e_d$ by (8). When $l$ is not large, the
pointwise argument in §2 proves (4) on this interval.
The same applies whenever all positive heights of $l$
stay below $C\sqrt F$. For the other intervals we next
justify excluding **all equal-sign steps**.

## 4. The partner displacement needed for the equal-sign test

We give a local estimate to be used in a stopping argument.
Here $l$ is large. Consider a prefix of one chosen interval
with the following conditions on its pre-steps.

* A set of exceptional steps contains those with equal signs
  and those with $j$ marked. It satisfies
  $\sum_{\rm exceptional}\eta A^2\le M^2$.
* On the other steps, $U_{ji}\ge1/(4H)$ for $y_i=s$ outside
  $\mathcal X$ and $U_{ji}\le3/(4H)$ on $\mathcal X$.

Then for a data constant $D_1$ independent of $D_0$, provided
$D_0$ is large enough, the displacement of $l$ from the
interval start is at most $D_1 S$ through the endpoint.

Use the retained terms of
[the signed work estimate](MIXED-SWITCH-RADIAL.md#4-signed-and-absolute-work-on-a-kept-run)
throughout this prefix. At a nonexceptional step retain
all $l$-active inputs in $\mathcal X$ and all $l$-active
inputs of label $-s$ on which $j$ is off. At exceptional
steps retain nothing. Thus
\[
 \Delta u_l=p_k^u+e_k^u,\qquad
 p_k^u=\sum_i b_{ik}\epsilon_i x_i,\quad
 b_{ik}=\eta v_k\beta_{i,k}\mathbf1_{\{\text{retained}\}},
 \qquad \epsilon_i=-s y_i .
\]
The total error length $E=\sum\|e_k^u\|$ satisfies
\[
 E\le B\sum_{\rm exceptional}\eta A+
             B\sum_{\rm other}\eta v R_j
    \le 3 B M+9 B\mathcal L\le C S .                         \tag{10}
\]
Indeed every omitted active input on a nonexceptional step
is active on $j$. For any subinterval with endpoints $a,b$
(used here as time indices),
\[
       T:=\sum_{a\le k<b}u_{l,k}\cdot p_k^u
          \le (A_b^2-A_a^2)/2+C M^2+\gamma\mathcal D
          \le C S^2 .                                        \tag{11}
\]
At nonexceptional steps this pairing removes from
$\eta w$ the partner's terms on $\mathcal X$ and its
exclusive correct terms. What remains is nonnegative
except for a possible $-\eta\gamma d$ on label $-s$,
since $j$ is unmarked and all its label-$s$ inputs
outside $\mathcal X$ are deep. Exceptional steps cost
$\sum\eta(A^2+q)/2$ there. This proves (11).

Until the first vertex with $W>0$, all retained terms
have positive sign. Write $V'=\sum_{i,k} b_{ik}$ over
this initial portion, including the step into that vertex,
or through the endpoint if none. Each retained input $i$
has strictly positive gate at its first use. At every
later use its gate is at least the sum of its earlier
masses $b_{ik}$ minus $B E$, by positivity of all input
inner products. Therefore
\[
        T\ge \tfrac12\sum_i(\sum_k b_{ik})^2
                          - C\eta^2\sum d_k-B E V' .
\]
Equations (10)–(11) give $V'\le C S$.

At that first positive vertex $b$ we have
$0<W_b\le\gamma H+B^2\eta H$ by (9) or the entering step.
For the remaining portion use the proof of
[(11) of the signed work estimate](MIXED-SWITCH-RADIAL.md#4-signed-and-absolute-work-on-a-kept-run).
We record the precise form needed here and below. On any
subinterval starting with $0<W_b\le2\gamma H$, with
error length $E'$ on it, write $V'=\sum b_{ik}$,
$T_{\rm abs}=\sum b_{ik}z_{li,k}$. Then
\[
       T\ge c_2((V')^2+T_{\rm abs})-
               C\left(W_b^2+(E')^2+\eta^2\sum d_k\right).      \tag{12}
\]
The argument does not require $l$ to be marked, or its
sign to be fixed on omitted steps. To see this directly,
put $P_0=\sum b_{ik}[\epsilon_i U_{li,b}]_+$,
$N_0=\sum b_{ik}[-\epsilon_i U_{li,b}]_+$. Pairing with
previous retained increments and using the separator gives
\[
\begin{split}
 T&\ge P_0-N_0+(V')^2/4-C\eta^2\sum d_k-BE' V',\\
 T_{\rm abs}&\le P_0+N_0+B(BV'+E')V'.
\end{split}
\]
Stop temporarily when $V'$ first reaches $D_2 S$, so
$V'\le(D_2+1)S$. The points with $|U_{li,b}|\le J S$
are collinear for $D_0$ sufficiently large after $J$.
Indeed three independent input vectors would bound
$\|u_{l,b}\|$ by a data multiple of $J S$. For sufficiently
large $J$ after $D_2$ the near points include all initially
negative gates used later, by (10) and displacement at
most $BV'+E'$. They include a maximizer $k_0$ of $W_b$.
The wrong terms cost at most $W_b V'$ in $N_0$. If any
near correct point $z$ starts nonnegative, every near
correct point lies on the ray from $k_0$ through $z$ by
the affine label separator, with bounded coefficients
by finiteness. Their initial heights are at least $-C W_b$.
Otherwise, up to first retained use of a near correct
point $z$, only previous correct terms starting above
$J S$ and the errors can increase its gate. Its initial
depth is at most $B^2P_0/(J S)+B E'$. Using the same
ray, or omitting these terms if never used, gives
\[
              N_0\le C(W_b+E') V'+C P_0 V'/(J S).
\]
Taking $J$ large enough to absorb the last term gives
(12) by Young's inequality. By (10)–(11) this forces
$V'\le C S$ with constants independent of $D_2,J,D_0$.
Choose $D_2$ larger, then $J$, then $D_0$, removing the
stop. This proves (12) and completes the displacement
bound by adding the two portions and the errors. All
constants through this argument used only the stated
exceptional budget $M^2$, independently of the later
way of verifying it.

## 5. Paying the equal-sign steps

If both rows are large, the equal-sign test in §3 pays
$A^2\le C\gamma^{-2} e_d$ on these steps. Suppose instead
that $j$ is not large and $l$ is large. Put
\[
           Z_+=\max_{y_i=s} z_{li},\qquad
           Z_-=\max_{y_i=-s} z_{li}.
\]
Use subscript $0$ locally for the start of this interval.
The initial ratio estimate is
\[
                Z_{+,0}\le C H S\max(1,Z_{-,0}).              \tag{13}
\]
At the original start, $v_0 Z_{-,0}>1$ by property 1.
Every positive $l$-gate of label $s$ has margin above one
by property 2, so $v_0 Z_{+,0}\le C H S$ by the norm bound
on $j$. At a reset the two magnitudes are comparable and
$l$ unmarked, so every deep label-$s$ gate on $l$ has
height at most $C S$, and the others are below $\gamma H$.

Fix a large data constant $D_3$ after §4. If
$Z_{-,0}\le D_3 S$, all positive initial heights of $l$
are at most $C H S^2$. They remain bounded by $C' H S^2$
on this interval. Apply the
[projected displacement lemma](SAME-ROW-RETURNS.md#1-a-projected-estimate-for-perturbed-steps)
with all active inputs, $v_k=\Delta u_{l,k}$ in its
notation, no errors, and scale a sufficiently large multiple
of $H S^2$. The sum of squared increments is at most
$B^2\eta\mathcal D$ and every prefix pairing sum is at
most $H^2/2$ since $u_l\cdot\Delta u_l=\eta a_l g_l$.
Thus §2's pointwise proof applies since $H S^2\le\sqrt F$.
No equal-sign exclusion or strip argument is needed here.

For $Z_{-,0}>D_3 S$, work provisionally while
\[
\begin{gathered}
 \|u_l-u_{l,0}\|\le 2D_1 S,\qquad
 U_{ji}>1/(4H)\quad(y_i=s,\ i\notin\mathcal X),\\
                  U_{ji}<3/(4H)\quad(i\in\mathcal X).
                                                               \tag{14}
\end{gathered}
\]
By taking $D_3$ large after $D_1$, this implies
$Z_-\ge Z_{-,0}/2$, $Z_+\le C H S Z_-$, and
$W\le\ell Z_-/4$ by (9). At equal signs the largest
label-$-s$ height contributes at least $\ell Z_-$
to the negative part of the decomposition of $s g_l$
by labels. Either $|g_l|\ge\ell Z_-/4$, or the positive
terms from outside $\mathcal X$ must sum to at least
$\ell Z_-/2$. In the second case those inputs are deep
on $j$ by (14) and have total residual at least
$c_3/(H S)$ by the bound on $Z_+$. Therefore in either
case, on equal-sign steps,
\[
                       A^2\le C H^2 S^2(q+e_d).               \tag{15}
\]

For all intervals needing the run argument, designate
the steps with $j$ marked or with equal signs as exceptional
and excluded. The bound for two large rows or (15), and
(8), give $A^2\le C(F/H^2)(q+e_d)$ there since $S\ge H$.
Thus by the choice of small $\kappa$ in (1) with $F$, the exceptional budget
required in §4 holds, with room to spare.

We check that the provisional conditions hold through the
interval. For two large rows only the last two conditions
of (14) need checking. The initial split is at $1/(2H)$.
An exit from either gate bound requires traversing one
of the strips $[1/(4H),1/(2H)]$, $[1/(2H),3/(4H)]$.
The sum of absolute gate increments starting in that
strip is at least $1/(8H)$ up to the first exit, since
each jump is at most $B^2\eta H\le1/(32H)$. On such a
pre-step of opposite signs the gate is deep with margin
at most $3/4$, so $j$ is marked. All equal-sign steps
are exceptional as well. The total possible variation
on exceptional steps is bounded by
\[
    B^2\sum_{\rm exceptional}\eta A
              \le C F\mathcal B/(H^2 M)\le C\kappa/H .
\]
This excludes a strip exit. Applied through the step into
any first failure, §4 gives displacement at most $D_1 S$,
excluding the other exit. Both arguments use only the
conditions at the pre-steps. This proves the claims without
any subsequent sign or mask restriction on $l$.

## 6. Summing the runs without a reset cost

In each interval still requiring the run argument, use
maximal consecutive runs of pre-steps with $W\ge\gamma v$,
retaining only those that reach $2\gamma v$. On a run
at nonexceptional steps $l$ is marked since the inputs
in $\mathcal X$ have margin at most $3/4$. At exceptional
steps we already pay $A^2$. In particular, on the union
of the retained runs,
\[
       \sum\eta v^2\le C F\mathcal B .
\]
As in
[the entry estimate](MIXED-SWITCH-RADIAL.md#3-runs-of-the-wrong-inputs-on-the-partner)
the run starting heights satisfy
\[
                   \sum_{[b,e)}W_b^2\le C F\mathcal B .        \tag{16}
\]
For completeness, each entry has a preceding pre-step in
the same chosen interval by (9), and
$W_b\le1.01\gamma v_{b-1}$. If $W_b>1.25\gamma v_b$
charge $C\gamma^2\eta^2 q_{b-1}$. Otherwise before first
reaching $2\gamma v$ either $v$ varies by a quarter of
$v_b$, paying $v_b^2$ via variation of $v^2$ bounded by
$C\sum\eta(v^2+q)$, or $W$ increases by at least
$\gamma v_b/4$. In the latter case
$|\Delta W|\le B^2\eta v$ pays $\gamma v_b^2$ by
$C\sum\eta v^2$. These bounds use $v=|a_l|$, so sign
changes do not affect them.

Use §4's retained increments on each such run and denote
its sum of error lengths by $E_{b,e}$. The following
distinction is useful for avoiding a large multiplier on
$\mathcal D$. The total length on exceptional steps over
all runs is at most $C F\mathcal B/M$. On nonexceptional
steps of runs $v^2\le C e_d$ without any factor $F$.
Hence Cauchy–Schwarz gives
\[
\begin{split}
 \sum_{[b,e)} E_{b,e}^2
  &\le C(F\mathcal B/M)^2+
             C\mathcal B\sum_{\rm runs}\eta R_j^2\\
  &\le C F\mathcal B+C\mathcal B\,\mathcal D/M^2
    \le C(F\mathcal B+\gamma\mathcal D).                      \tag{17}
\end{split}
\]
Here $x\ge M/9$ and $F\ge\gamma^{-2}$. The chosen row
may differ between intervals. All run steps are disjoint.

On a retained run (12) applies since $W_b\le1.01\gamma H$.
At nonexceptional steps the part of $\eta w$ outside
$u_l\cdot p_k^u$ includes all the terms of $\eta p$ except
those from exclusive correct inputs of $l$, up to a loss
of at most $\eta\gamma d$. Those missing positive terms
are included in $T_{\rm abs}$. Moreover $[-\eta w]_+$
costs at most the absolute retained work on the step
plus $\eta\gamma d$. Exceptional steps cost
$\eta(A^2+q)/2$. Off the retained runs, $W<2\gamma v$
and on nonexceptional steps $w\ge p-3\gamma d$ exactly
as in the one-sided proof. Thus (12), (16), (17) and
$\eta\le\gamma$ give (4) after summation. Include also
the pointwise intervals of §§3 and 5. This proves (5)
over the entire prefix preceding the final interval
set aside in §3, with a single application of the band
argument. No term proportional to the number of changes
of row, or to the radius at those changes, was used.

## 7. The final interval with a locked row

Suppose the final interval begins at pre-step $t$. Each
unmarked large row $h$ there has all wrong gates below
$\gamma |a_{h,t}|$ because the signs agree. We use the
[finite large-row estimate](MACROSCOPIC-WRONG-GATE.md#1-a-one-row-finite-estimate)
on this interval. It applies to arbitrary positive residuals
of total mass at most one. For $D_0$ sufficiently large
and the step and $\gamma$ small, it gives a fixed sign
and $|a_{h,k}|\ge |a_{h,t}|/2$. We need the refinement
\[
\begin{split}
 a_{h,n}^2&\ge (1-C\gamma^2)a_{h,t}^2,\\
 \eta\sum_{t\le k<n}\Big(a_h^2 R_h+
             |a_h|\sum_i\beta_i z_{hi}\Big)&\le C a_{h,n}^2 .
                                                               \tag{18}
\end{split}
\]
Here and below all readouts in sums are at the pre-step.

To verify (18), reset as in that proof at the pre-step of
the first wrong opening if all wrong gates are initially
off. The earlier part has nondecreasing readout magnitude,
and total $\eta\sum |a_h|R_h$ at most a constant times
the reset magnitude, by the first-activation estimate in
[§1 of the correct-only argument](CORRECT-ONLY-LARGE-ROW.md#1-reduction-to-the-first-opening).
The same applies through the end if no opening occurs.
If a wrong gate is initially active use $t$ as the reset.
Write $a_*>0$ for the magnitude at reset,
$V'=\eta\sum |a_h|R_h$ thereafter, $P$ for the maximum
magnitude thereafter, and $T'=\sum(\Delta a_h)^2$. Use
$E',F'$ for the initial positive and negative work sums
of that proof (the equivalents of $P_0,N_0$ in §4).
The finite large-row proof, with its excluded stop already
established, gives
\[
\begin{split}
 F'&\le C((\gamma+\eta)a_* V'+E'/J),\\
 a_{h,n}^2&\ge a_*^2+2(E'-F')+(V')^2/2+T'-B^2\eta P V',\\
 P^2&\le a_*^2+2E'+B^2(V')^2+T' .
\end{split}
\]
Here $J$ can be taken sufficiently large before fixing
$D_0$. Bound $P$ by $a_*+\sqrt{2E'}+BV'+\sqrt{T'}$,
and use Young's inequality on the terms containing
$(\gamma+\eta)a_* V'$ and $\eta P V'$. Since
$\eta\le\gamma$, the result is
\[
 a_{h,n}^2\ge (1-C\gamma^2)a_*^2+c_4((V')^2+E'+T') .
\]
Thus the total $\eta\sum |a_h|R_h$ and the maximum
magnitude are at most $C |a_{h,n}|$. Every wrong gate is
at most $\gamma |a_{h,t}|+B^2\eta\sum |a_h| R_h$ by
its initial height and the displacement bound. Its total
negative work is therefore at most $C a_{h,n}^2$, summed
over wrong inputs. The squared readout identity bounds
the signed sum above by $a_{h,n}^2/2$, proving (18).

If only one such row is being used, write $o$ for its
partner. At steps when $o$ is unmarked, the negative work
of $o$ from its wrong inputs is bounded by
\[
                 \gamma a_o^2 R_o+|a_h|\sum_i\beta_i z_{hi}.
\]
Indeed every deep wrong gate there has positive margin,
so its contribution in absolute value is bounded by its
partner's on that input. When $o$ is marked,
$|a_o g_o|+a_o^2\le C(q+e_d)$. By (18) and telescoping
the signed work of $o$, this gives
\[
 \eta\sum_{t\le k<n}|a_o g_o|
       \le C(A_n^2+\mathcal B+\gamma\mathcal D_o),\qquad
          \mathcal D_o=\eta\sum_{t\le k<n}a_o^2R_o .
\]
On unmarked steps twice the total absolute gate work
bounds the contribution to $a_o^2 R_o$ from heights
at least $|a_o|/2$. The absolute gate work in turn is
at most $|a_o g_o|$ plus twice the negative work just
bounded. On marked steps pay directly. Use the individual
band displacement bound of §2 with cut at $|a_o|/2$.
The sum of completed starting squares is paid by
$C\eta\sum |a_o g_o|+C\eta^2\sum q$, by variation of
$a_o^2$ on unchanged-sign exits and the last jump on
sign exits. The unfinished square costs at most $4A_n^2$.
Absorbing $C\gamma\mathcal D_o$ proves
\[
              \eta\sum_{t\le k<n}d_k\le C(A_n^2+\mathcal B).
                                                               \tag{19}
\]

If both rows are large, the locked rows at $t$ account
for at least $(1-\gamma^2)A_t^2$ of the squared magnitude.
Thus (18) yields $A_n^2\ge(1-C\gamma^2)A_t^2$.

When just one row is large, the large row $h$ has magnitude
at least $A_t/4$ at the cut, hence at least $A_t/8$
throughout. To see that the same small relative loss
holds up to the budget term, suppose $A_n<A_t$. Take
the suffix after the last state with $A>2A_t$, or start
at $t$ if none. Its initial magnitude is at least $A_t$
by the jump bound and $A_t\ge M/3$. On it $A\le2A_t$ so
the large row has magnitude at least $A/16$. Whenever it
is marked exclude the step at cost $C e_d$ for $A^2$.
On remaining steps only the other row can be marked,
and it has norm at most $C S$. The pointwise argument
of §2 gives (4) and therefore (5) on this suffix, proving
\[
             A_n^2\ge(1-C\gamma^2)A_t^2-C F\mathcal B .
\]
Combine with (19) and the prefix estimate of §6. There is
just one such cut, so this proves both inequalities of (2)
with $F$ under (3). Empty prefix or final interval causes
no extra term.

## 8. Removing the preliminary bounds

The constants above are uniform in $\Lambda$. In choosing
them one first takes the constants needed for (10)–(12)
under the provisional exceptional budget, then $D_0$ large
enough also for (18), then $D_3$, then the smallness constant
in (1) with $F$. In particular $D_0$ affects the cost in
(13)–(15) but not the size of the provisional error budget
in §4. Reduce the smallness constant to ensure that the
conclusion gives $A_n\ge 3M/4$ under (3).

Choose $\Lambda=L_0 H^2$ with a large data constant $L_0$.
Then $F=L_0^4 H^{14}+H^2\gamma^{-2}$ is within a fixed
factor of $F_*$. Take the smallness constant in (1)
correspondingly smaller. Suppose there is a first vertex
at which $A<M/2$ or the clock $\mathcal L$ exceeds
$\Lambda H/2$. Up to and including that vertex (3) holds,
since a readout jump is at most $M/1000$ and a clock
increment is at most $\eta H$. Thus (2) with $F$ holds
on every prefix up to that vertex, preventing the amplitude
exit.

Group the pre-steps through this passage by the dyadic
ranges $b\le A<2b$ with $b=2^{-r}H$, $r=0,1,\ldots$.
For each nonempty range use the prefix estimate at its
last pre-step vertex. As $b\ge M/4$ on such a range,
the bound on the preceding $\mathcal D$ is
$C H^2(b^2+F\mathcal B)\le C' H^2 b^2$. The last step
adds at most $4\eta b^2$. Thus the contribution of the
range to the clock is at most $C H^2 b$, regardless of
the number of visits. Summing the geometric series gives
$\mathcal L\le C H^3$ with a constant independent of
$L_0$. Take $L_0$ larger than twice this constant. The
clock exit is impossible as well. This proves (2)
without either preliminary bound.

## 9. Finite checks

Run `python -B verify_o8_switch_radial_transfers.py`.
The exact arithmetic checks used 26 truncated rational
unit-circle paths with 91 comparable resets and 174 changes
of the partner's sign. They also checked 1,872 instances of
the two alternatives in (15), 36 scale comparisons and
324 last-visit estimates with repeated visits to dyadic
ranges. The paths and scalar contributions in this replay
are constructed to test the inequalities and cuts. They
are not claimed to be logistic trajectories. The retained
work algebra is tested separately in the
[one-sided replay](verify_o8_mixed_switch_radial.py).
