# O8 — a weighted budget for two large hidden rows

Use the simultaneous two-row logistic iteration at $L\ge4$,
$0<\varepsilon\le1$, with the notation of
[the transfer estimate](SWITCH-RADIAL-TRANSFERS.md). In
particular $U_{hi}=u_h\cdot x_i$, $z_{hi}=[U_{hi}]_+$,
$m_i=y_i\sum_h a_h z_{hi}$, $\beta_i=\omega_i/(1+\exp m_i)$,
and
\[
 R_h=\sum_{z_{hi}>0}\beta_i,\quad
 g_h=\sum_i y_i\beta_i z_{hi},\quad
 \Delta a_h=\eta g_h,\qquad
 \Delta u_h=\eta a_h\sum_{z_{hi}>0} y_i\beta_i x_i .
\]
Write $B=2L+1$, $\ell=\min_i\omega_i/(1+e)>0$,
$A=\|a\|$, $q=\|g\|^2$, $d=\sum_h a_h^2R_h$. For a
threshold $\gamma_0$ put
\[
 r_h^d=\sum_{z_{hi}\ge\gamma_0|a_h|}\beta_i,\qquad
 e_d=\sum_h a_h^2(r_h^d)^2,\qquad
 b_\xi=\xi q+e_d/\xi,\quad 0<\xi\le1 .
\]
On an interval $I$ of steps set
$\mathcal B_\xi(I)=\eta\sum_I b_\xi$ and
$\mathcal D(I)=\eta\sum_I d$. Omit the interval for
the full segment $[0,n)$. Assume nonzero readouts at
the vertices, as in the transfer estimate. A gate
counted in $r_h^d$ is deep. A row with a deep gate of
margin at most one is marked, and then
$a_h^2\le e_d/\ell^2$.

## 1. Results

There are data constants $\delta,c,\kappa>0$ sufficiently
small and $D,C\ge1$ sufficiently large with the following
properties. For $H\ge1$, require
\[
 \gamma_0=\delta H^{-2},\qquad 0<\eta\le c\,\xi\gamma_0,\qquad
 A\le H,\qquad \|u_1\|,\|u_2\|\ge D H                         \tag{1}
\]
at all vertices, including both endpoints. All constants
are uniform in $\xi$, $H$ and the length of the segment.

**Mixed start.** Let $M=A_0$ and suppose the initial
vertex is a mixed switch of
[the mixed-switch proof](MIXED-SWITCH-INTERVALS.md#1-statement),
using an inactive wrong witness, a near-gate cutoff at
most $1/(4H^2)$ times the magnitude of its readout, and
a quiet threshold below a sufficiently small data constant.
If
\[
                  \mathcal B_\xi\le\kappa M^2/H^6,
\]
then
\[
\begin{split}
  \mathcal D &\le C H^2(A_n^2+H^6\mathcal B_\xi),\\
  A_n^2 &\ge (1-C\gamma_0^2)M^2-C H^6\mathcal B_\xi ,
  \qquad A_k\ge M/2\quad(0\le k\le n).                         \tag{2}
\end{split}
\]
Neither signs nor the identity of the larger readout
need be fixed. We use only two facts at the mixed start.
The signs are opposite, and any input with an active
wrong gate has margin above one. Indeed all inputs
active on the switch row have margin above one. Outside
that mask the partner is off on its wrong label by
[the grid crossing at a mixed switch](MIXED-SWITCH-INTERVALS.md#31-keeping-the-original-large-margins-apart).
The inactive witness differs from the active nearest-diagonal
wrong point, so no lower bound on that point's height
is needed. The proof also applies with just those two
initial facts.

**Pure start.** Suppose at any vertex $t$ either row
has only correct active inputs or has no active inputs.
Without a smallness assumption on $\mathcal B_\xi$,
for every subsequent horizon satisfying (1) one has
\[
     \mathcal D([t,n))\le C(A_n^2+\mathcal B_\xi([t,n)))
                         \le C(H^2+\mathcal B_\xi([t,n))).     \tag{3}
\]
This assertion only concerns the segment from $t$ onward.

We write $\gamma=\gamma_0$ below. We will use the two
weights in the following inequalities.
\[
\begin{split}
 \|\Delta a\|^2&=\eta^2 q\le(\eta/\xi)\eta b_\xi,\qquad
             2 b\sqrt q\le \xi q+b^2/\xi\quad(b\ge0),\\
 |\Delta(a_h^2)|&\le\eta(\xi q+a_h^2/\xi)+\eta^2 q .          \tag{4}
\end{split}
\]
For example on a marked row
$a_h^2/\xi+|a_h g_h|\le C b_\xi$. Whenever
$A^2\le C_0\gamma^{-2}e_d$ we have
$A^2/\xi+A\sqrt q\le C(1+C_0)\gamma^{-2} b_\xi$.
We never replace $\eta\sum q$ by a uniform multiple of
$\mathcal B_\xi$.

## 2. One locked row and the pure start

In fact (3) holds if at $t$ one row $h$ has every
wrong height at most $\gamma |a_{h,t}|$. By
[(18) of the transfer proof](SWITCH-RADIAL-TRANSFERS.md#7-the-final-interval-with-a-locked-row)
the row keeps its sign and satisfies
\[
 a_{h,n}^2\ge (1-C\gamma^2)a_{h,t}^2,\qquad
 \eta\sum_{[t,n)}\left(a_h^2 R_h+
              |a_h|\sum_i\beta_i z_{hi}\right)\le C a_{h,n}^2 .
                                                                  \tag{5}
\]
This is a single-row bound with arbitrary positive residuals
of sum at most one. It uses only the cap, a sufficiently
large initial hidden norm compared with $H$, small $\gamma$
and $\eta\le c\gamma$. In that proof the squared readout
jumps are retained with positive sign. It needs no budget
on $q$. An inactive row stays fixed and satisfies (5)
directly.

For the other row $o$ put $w_o=a_o g_o$ and
$N_o=|a_o|\sum_{y_i a_o<0}\beta_i z_{oi}$.
On unmarked steps
\[
               N_o\le\gamma a_o^2 R_o+|a_h|\sum_i\beta_i z_{hi}.
\]
Indeed any deep wrong gate there has positive margin, so
the partner's absolute contribution is larger. On marked
steps use $|w_o|+a_o^2\le C b_\xi$ directly. Telescoping
$\Delta(a_o^2)=2\eta w_o+\eta^2 g_o^2$ bounds the signed
work above by $a_{o,n}^2/2$ in units of $\eta$.
Since $[-w_o]_+\le N_o$, (5) now gives, with all sums
over $[t,n)$,
\[
 \eta\sum |w_o|\le C(A_n^2+\mathcal B_\xi([t,n))
                       +\gamma\mathcal D_o),\qquad
 \mathcal D_o=\eta\sum a_o^2 R_o .
\]
Use the individual
[band displacement bound](MIXED-SWITCH-RADIAL.md#6-from-radial-variation-to-both-hidden-rows)
with gate cutoff $|a_o|/2$. For clarity, on each band
of fixed pre-step sign and magnitude between half and
twice its starting magnitude $m$, the cost in
$\mathcal D_o$ is bounded by $C m^2$ plus $C$ times
the same cost restricted to gates at or above the
cutoff. Indeed the other active evaluations are bounded
by $C m$ at both ends of their steps. Apply the
[small-functional displacement bound](POLYNOMIAL-CAP-DRIFT.md#1-displacement-from-small-active-heights)
and test the displacement on the signed label separator.
On unmarked steps the restricted cost before the factor
$\eta$ is at most $2(|w_o|+2N_o)$, and on marked steps
it costs $C b_\xi$. Include the first exit step in each
band. For unchanged-sign exits the variation of $a_o^2$
pays the starting square, and for sign exits the last
squared jump pays it up to a factor four. Thus completed
starting squares cost $C\eta\sum |w_o|+C\eta^2\sum q$.
An unfinished one costs at most $4A_n^2$. Use (4) and
absorb $C\gamma\mathcal D_o$ at small $\delta$. Adding
the first term of (5) inside the sum proves (3).

## 3. The mixed start and the changes of row

For this proof only, first impose
\[
       A\ge M/3,\qquad \mathcal D\le K H^4                    \tag{6}
\]
with $K\ge1$ a large data constant fixed at the end.
We use the stronger budget form of the conclusion with
$\gamma^{-2}\mathcal B_\xi$ in place of
$H^6\mathcal B_\xi$ up to the last conversion of
constants. In particular we can require
\[
          \gamma^{-2}\mathcal B_\xi\le\kappa_1 M^2/H^2       \tag{7}
\]
for arbitrarily small fixed $\kappa_1$ by taking
$\kappa$ small after $\delta$, since $\gamma^{-2}=\delta^{-2}H^4$.
By (4) each jump is at most $\sqrt{\eta\mathcal B_\xi/\xi}$
and can be made at most $M/1000$. Each ratio $|a_h|/A$
then changes by at most $1/100$ per step.

Let $t$ be the first equal-sign pre-step at which all rows
of magnitude at least $\gamma A$ are unmarked, or let
$t=n$ if none exists. In the former case these unmarked
rows have no wrong height at or above $\gamma |a_h|$,
since both readouts have the same sign. They account
for at least $(1-\gamma^2)A_t^2$. Thus (5) and §2 give
\[
 A_n^2\ge (1-C\gamma^2) A_t^2,\qquad
 \mathcal D([t,n))\le C(A_n^2+\mathcal B_\xi([t,n))).         \tag{8}
\]
These inequalities hold also for the empty suffix.

On $[0,t)$ partition as in
[§3 of the transfer proof](SWITCH-RADIAL-TRANSFERS.md#3-selecting-the-intervals).
Choose a row $j$ initially of largest magnitude. Keep
$x=|a_j|\ge A/3$ and write $l$ for its partner,
$v=|a_l|$, $s=\operatorname{sgn}(a_j)$. Thus $s$ stays
fixed on a piece. Before a first fall below $A/3$ in
the chosen readout, reset to $l$ at a pre-step with
both rows unmarked and old ratio in $[0.45,0.55]$.
Such a pre-step exists. Indeed between the last visit
at or above $0.55$ and the first subsequent visit at or
below $0.45$ in that passage, interior pre-steps must
account for at least $0.08$ in ratio variation. If each
had a marked row then $e_d\ge c_1 A^2$ there. By (4)
their total ratio variation is at most
\[
         \sum 2\eta\sqrt q/A
              \le\sum\eta(\xi q+A^2/\xi)/A^2
              \le C\mathcal B_\xi/M^2 ,
\]
which is too small. Both unmarked implies opposite signs
here by the choice of $t$. The reset starts a new piece
at ratio above $0.8$. This procedure advances strictly
and needs no reset at the terminal vertex.

Call a step exceptional if signs agree or $j$ is marked.
On these steps $e_d\ge c_2\gamma^2 A^2$ by the choice
of $t$ and $x\ge A/3$. In particular, on the entire
prefix,
\[
 \sum_{\rm exceptional}\eta(A^2/\xi+A\sqrt q)
                                  \le C\gamma^{-2}\mathcal B_\xi.
                                                                  \tag{9}
\]
At the start of each piece set
$\mathcal X=\{i:y_i=s,\ U_{ji}\le1/(2H)\}$ and keep
this set fixed. Write $W=\max_{i\in\mathcal X}z_{li}$
with empty maximum zero. Initially $W<\gamma v$ by
the mixed-start facts or the unmarked opposite-sign
reset, since these margins are at most $1/2$.
Through the piece the signed evaluations on $j$ remain
below $3/(4H)$ for $\mathcal X$ and above $1/(4H)$ for
the other label-$s$ points. Indeed an exit would require
variation at least $1/(8H)$ starting in the intervening
strip, as each jump costs at most $B^2\eta H\le1/(32H)$.
Every such pre-step is exceptional. At opposite signs
the gate is deep with margin at most $3/4$. But by (9),
(6) and (7) the exceptional variation is at most
$C\gamma^{-2}\mathcal B_\xi/M\le C\kappa_1/H$.

## 4. Weighted entry and work estimates

In each piece consider maximal consecutive runs on
which $W\ge\gamma v$, keeping only those attaining
$W\ge2\gamma v$. On their nonexceptional steps $l$
is marked, by the strip bound on $\mathcal X$. Consequently
\[
            \sum_{\rm kept}\eta v^2/\xi
                          \le C\gamma^{-2}\mathcal B_\xi .     \tag{10}
\]
For run starts $b$,
\[
                       \sum_b W_b^2
                          \le C\gamma^{-2}\mathcal B_\xi .     \tag{11}
\]
In fact $b$ has a preceding pre-step on the same piece
and $W_b\le(\gamma+B^2\eta)v_{b-1}\le1.01\gamma v_{b-1}$.
If $W_b>1.25\gamma v_b$, use
$W_b^2\le C\gamma^2\eta^2 q_{b-1}$. Otherwise, up to
first reaching $2\gamma v$, either $v$ varies from
$v_b$ by at least $v_b/4$ or $W$ increases by at
least $\gamma v_b/4$. In the first case pay $v_b^2$
by variation of $v^2$ using (4), namely
$C\sum(\eta v^2/\xi+\eta\xi q+\eta^2 q)$. In the second,
$|\Delta W|\le B^2\eta v$ and comparability pay
$\gamma v_b^2$ by $C\sum\eta v^2$. These estimates
sum by (10) and disjointness. In particular they work
when the partner readout changes sign.

Retain the increments $p_k^u$ of the partner from
[§4 of the transfer proof](SWITCH-RADIAL-TRANSFERS.md#4-the-partner-displacement-needed-for-the-equal-sign-test).
At nonexceptional steps take the $l$-active inputs
in $\mathcal X$ and the $l$-active inputs of label $-s$
where $j$ is off. At exceptional steps take none.
The error length on a run $I$ is
$E_I=\sum_I\|\Delta u_l-p_k^u\|$. On exceptional steps
the total error length over all runs is at most
$C\gamma^{-2}\mathcal B_\xi/M$ by (9). On all others
the length per step is at most $B\eta vR_j$, since
every omitted active input is active on $j$. There
$v^2\le C e_d$. By Cauchy–Schwarz and $x\ge M/9$,
\[
\begin{split}
 \sum_I E_I^2
    &\le C(\gamma^{-2}\mathcal B_\xi/M)^2+
                    C\xi\mathcal B_\xi\sum_{\rm kept}\eta R_j^2\\
    &\le C\gamma^{-2}\mathcal B_\xi+
                           C\mathcal B_\xi\mathcal D/M^2\\
    &\le C(\gamma^{-2}\mathcal B_\xi+\gamma\mathcal D).
                                                                  \tag{12}
\end{split}
\]
The last two lines use (7). No adverse power of $\xi$
enters this estimate.

Put $w=a\cdot g$ and let $p$ be zero on exceptional
steps and $\sum_{m_i>1}\beta_i m_i$ elsewhere.
We claim that on the whole prefix
\[
 \eta\sum_{k<t} w_k\ge
     c_3\eta\sum_{k<t}(p_k+[-w_k]_+)
       -C(\gamma^{-2}\mathcal B_\xi+\gamma\mathcal D([0,t))).
                                                                  \tag{13}
\]
In applying (12) here, one can and does use only
$\mathcal D([0,t))$ on its right, since the sums on
the runs involve only that prefix.

Here is a direct verification of the retained-work hypotheses.
On a prefix of a kept run starting at $b$ write
\[
 p_k^u=\sum_i b_{ik}\epsilon_i x_i,\qquad
 b_{ik}=\eta v_k\beta_{i,k}\mathbf1_{\{\text{retained}\}},
 \quad \epsilon_i=-s y_i,\qquad
 V=\sum b_{ik},\quad T=\sum u_{l,k}\cdot p_k^u,\quad
 T_{\rm abs}=\sum b_{ik}z_{li,k}.
\]
In $\eta w$ at a nonexceptional step the terms left
after subtracting $u_l\cdot p_k^u$ are nonnegative
apart from a possible cost $\gamma\eta d$ on label
$-s$ where $j$ is shallow. Indeed every label-$s$
point outside $\mathcal X$ is deep on $j$ and has
margin above one. The readout square identity and
(9) therefore give
\[
         T\le H^2/2+C\gamma^{-2}\mathcal B_\xi+\gamma\mathcal D .
\]
With $S=\sqrt K H$, (6)–(7) and (12) imply
$T\le C S^2$, $E_I\le C S$, and
$\eta^2\sum d_k\le C S^2$. Also $0<W_b\le1.01\gamma H$.
Take $D$ in (1) sufficiently large compared with
$\sqrt K$. The signed retained-work estimate
[(12) of the transfer proof](SWITCH-RADIAL-TRANSFERS.md#4-the-partner-displacement-needed-for-the-equal-sign-test)
then gives
\[
 T\ge c_4(V^2+T_{\rm abs})-
             C(W_b^2+E_I^2+\eta^2\sum d_k).                   \tag{14}
\]
For precision, the only scale requirements in that proof
are the preceding bounds on $T,E_I,W_b$, squared increments
and the lower norm bound for $u_{l,b}$ relative to $S$.
The displacement from omitted steps is bounded directly
by $E_I$, without an estimate on a residual clock.
Briefly, stop temporarily at $V\ge C_4 S$. In the expansion
at $b$ write $P_0,N_0$ for the sums of $b_{ik}$ times
the positive and negative parts of $\epsilon_i U_{li,b}$.
The separator gives
\[
    T\ge P_0-N_0+V^2/4-C\eta^2\sum d_k-B E_I V .
\]
Points with $|U_{li,b}|\le J S$ are collinear for $D$
sufficiently large after $J$ and $K$, by the finite
grid. For $J$ large after $C_4$, these include all
initially negative inputs used by the stop and a maximizer
of $W_b$. The same ray and first-use argument of the
cited proof gives
$N_0\le C(W_b+E_I)V+C P_0 V/(J S)$.
Indeed wrong inputs start at height at most $W_b$.
If any near correct point starts nonnegative, all near
correct points lie on the ray from the maximizer through
it. Otherwise the first retained near correct point
has initial depth at most $B^2 P_0/(J S)+B E_I$, since
earlier retained wrong terms only decrease its gate.
Use the ray through this point if one is used.
Also $T_{\rm abs}\le P_0+N_0+B(BV+E_I)V$.
Absorb the $P_0$ error and apply Young's inequality.
The upper bound on $T$ now forces $V\le C S$ with a
constant independent of $C_4,J,K,D$. Choose $C_4$
larger, then $J$, then $D$ sufficiently large relative
to $\sqrt K$. This proves (14) through the entire run.

In (13) the positive terms of $\eta p$ on a kept run
are covered by the nonretained remainder up to
$\gamma\eta d$, except for exclusive correct terms
on $l$ included in $T_{\rm abs}$. The negative part
of $\eta w$ on nonexceptional steps costs at most
the absolute retained work plus $\gamma\eta d$.
Exceptional steps cost $\eta A\sqrt q$ as in (9).
Off these runs $W<2\gamma v$, so at nonexceptional
steps $w\ge p-3\gamma d$. The partner's wrong inputs
in $\mathcal X$ cost at most $2\gamma v^2 R_l$,
and negative terms of label $-s$ cost at most
$\gamma x^2R_j$. Thus (11), (12), (14) and
$\eta\le\gamma$ prove (13) with data constants
independent of $K,D$.

## 5. Weighted band and endpoint accounting

Use the prefix $[0,t)$, writing
$\mathcal D_p=\mathcal D([0,t))$,
$\mathcal P=\eta\sum_{k<t}p_k$ and
$\mathcal V=\sum_{k<t}|\Delta(A_k^2)|$. By (13),
$\Delta(A^2)=2\eta w+\eta^2 q$ and
$\mathcal V\le A_t^2-M^2+4\eta\sum_{k<t}[-w_k]_+$,
\[
 \mathcal P+\mathcal V\le
 C_5(A_t^2-M^2)+C_6(\gamma^{-2}\mathcal B_\xi+\gamma\mathcal D_p)
                                                                  \tag{15}
\]
with positive fixed coefficients. We need
\[
\begin{split}
 \mathcal D_p&\le C(\gamma^{-2}\mathcal B_\xi+
                                      H^2\mathcal P+\gamma Z),\\
 Z&\le C(M^2+\mathcal V+\mathcal D_p+
                            \gamma^{-2}\mathcal B_\xi+H^2\mathcal P),
                                                                  \tag{16}
\end{split}
\]
where $Z$ is the sum of the squared starting magnitudes
of the individual bands used in §2. Here take the actual
deep cutoff $\gamma|a_h|$ in the displacement estimate.
Both ends of each step using a shallow gate have that
evaluation bounded in absolute value by $C\gamma m$
on a band starting at $m$, as $\eta\le\gamma$. For
the complementary terms
\[
 \eta\sum_{k<t,h}a_{h,k}^2 r^d_{h,k}
                         \le C\gamma^{-2}\mathcal B_\xi+H^2\mathcal P .
\]
Use (9) on exceptional steps, (4) on marked rows, and
the fact that all other deep gates have margin above one.
This proves the first bound of (16).

For the second bound use the upward-exit argument of
[§2 of the transfer proof](SWITCH-RADIAL-TRANSFERS.md#2-a-common-estimate-used-before-and-after-cuts).
We spell out the weights. Call a pre-step admissible for
the tested row if it is nonexceptional and the tested
row is unmarked. The sum of $\eta |a_h g_h|$ on all
inadmissible steps costs $C\gamma^{-2}\mathcal B_\xi$
by (4), (9). All squared readout jumps, including those
at exits and sign changes, cost at most
$(\eta/\xi)\mathcal B_\xi$ in total.

At an unchanged-sign upward exit charge the starting
square $m^2$ directly to squared jumps if any vector
jump is at least $m/100$, or to the band's contributions
to $\mathcal V,\mathcal D_p$ if either is at least
$\mu m^2$ for small fixed $\mu>0$. Otherwise through
the first crossing of $5m/3$ the partner magnitude
is comparable to its start $v_0'$ and at least a
data multiple of $m$, since $(v_0')^2\ge(3-\mu)m^2$.
Both signs are fixed on this portion. The gate variations
are at most $C\mu m$ on the tested row and
$C\mu m^2/v_0'$ on its partner. If there is no
admissible pre-step before the first crossing of $1.1m$,
pay the starting square by the initial rise, using the
inadmissible work and squared jumps just bounded.
Otherwise use such a pre-step as the reference. During
the late rise from the last crossing of $4m/3$ up to
first reaching $5m/3$, the partner magnitude is at
most its reference value by the small variation of
$A^2$. At admissible pre-steps a correct gate of height
$z>2H$ was already deep and light at the reference.
If $X$ is the current tested magnitude, its present
margin is at least
$(X-1.1m)z-C\mu m^2\ge c_5 Xz$
by the two gate-variation bounds and the positive
reference margin. Thus such contributions are paid
by $C p$. Smaller deep correct gates cost $2H^2p$,
and shallow ones cost $\gamma d$. The rise accounts
for a fixed fraction of $m^2$ by the squared readout
identity. This proves the upward charge. A downward
exit with fixed sign reduces the next square by a
factor at least four. After an upward exit the next
square is at most $8m^2$ plus twice the last squared
jump. After a sign change it is at most the last
squared jump. Sum over starts and absorb a quarter
of $Z$ to obtain (16). The bands have multiplicity
at most two in the joint charges.

Combine (15)–(16) and absorb $C H^2\gamma\mathcal D_p$
by small $\delta$, keeping the signed change. This gives
\[
 \mathcal D_p\le C_7 H^2(A_t^2-M^2)+
             C_8 H^2\gamma^{-2}\mathcal B_\xi+C_8\gamma M^2 .
\]
The positive coefficient $C_7$ after division by
the absorption factor is bounded above and below.
Substitute in
$M^2\le A_t^2+C(\gamma^{-2}\mathcal B_\xi+\gamma\mathcal D_p)$
from (15) and divide by $1+C C_7\gamma H^2$. Hence
\[
 A_t^2\ge (1-C\gamma^2)M^2-C\gamma^{-2}\mathcal B_\xi,\qquad
 \mathcal D_p\le C H^2(A_t^2+\gamma^{-2}\mathcal B_\xi).
\]
Together with (8) this proves the inequalities for the
whole segment with $\gamma^{-2}$ as the budget factor,
under (6).

## 6. First passage and uniformity

The constants in the last two estimates and their
combination with (8) are independent of $K,D,\xi,H$
and of sufficiently small $\delta$. In particular the
factor $\gamma^{-2}$ multiplies the budget, while the
term absorbed in §5 has coefficient $C H^2\gamma$
with a fixed data constant. Choose $\delta,c$ small
enough for these arguments, then $K$ sufficiently large
and $D$ large enough for (5), (14). Take $\kappa_1$
and then $\kappa$ sufficiently small in (7). The derived
bounds then give $A_n\ge 3M/4$ and
$\mathcal D\le C_9 H^4$ under (6), with $C_9$ independent
of $K$, so we take $K>2C_9+2$.

If there is a first vertex with $A<M/2$ or with
accumulated $\mathcal D>K H^4/2$, include that vertex
in a prefix. Condition (6) still holds through it by
the jump bound and $\eta d\le\eta H^2$. The two derived
inequalities on this prefix preclude either first exit.
This removes (6). Finally
$\gamma^{-2}=\delta^{-2}H^4\le\delta^{-2}H^6$,
giving (2) after adjusting the data constants. The proof
uses only squared jumps or weighted Young inequalities
on paid steps for the readout costs, including the
choice of new rows and the entry heights. It imposes
no lower bound on $\xi$.
