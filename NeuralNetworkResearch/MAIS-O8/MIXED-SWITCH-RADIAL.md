# O8 — a polynomial radial estimate from a mixed switch

Consider the simultaneous logistic update at width two, $L\ge4$,
$0<\varepsilon\le1$. Use
\[
\begin{gathered}
 x_i=(1,p_i,c_i),\quad y_i=\operatorname{sgn}(c_i-p_i),\quad
 B=2L+1,\quad U_{hi}=u_h\cdot x_i,\quad z_{hi}=[U_{hi}]_+,\\
 A=\|a\|,\quad m_i=y_i\sum_h a_h z_{hi},\quad
 \beta_i=\omega_i/(1+\exp m_i),\quad
 R_h=\sum_{z_{hi}>0}\beta_i,\quad
 g_h=\sum_i y_i\beta_i z_{hi},\\
 \Delta a_h=\eta g_h,\qquad
 \Delta u_h=\eta a_h\sum_{z_{hi}>0}y_i\beta_i x_i .
\end{gathered}
\]
The weights sum to one. Write $\ell=\min_i\omega_i/(1+e)>0$.
We have $\|x_i\|\le B$, all input inner products are positive,
and $y_i(0,-1,1)\cdot x_i\ge1$.

On a segment of $n$ steps let
\[
 q=\|g\|^2,\quad d=\sum_h a_h^2 R_h,\qquad
 r_h^d=\sum_{z_{hi}\ge\gamma |a_h|}\beta_i,\quad
 e_d=\sum_h a_h^2(r_h^d)^2,\qquad
 \mathcal D=\eta\sum_{k<n}d_k,\quad
 \mathcal B=\eta\sum_{k<n}(q_k+e_{d,k}).
\]
Both readouts will be nonzero. Gates counted in $r_h^d$ are
called deep. A row is marked at a step when it has a deep
gate with $m_i\le1$. Its squared readout then costs at most
$e_d/\ell^2$. All constants below are data constants unless
otherwise specified.

## 1. A one-sided estimate

Let $H,K,\Lambda\ge1$, $0<c\le1$, $M=A_0>0$. Choose distinct
rows $j,l$, a sign $s$, and write
\[
                 a_j=s x,\qquad a_l=-s v .
\]
Assume at every vertex including the terminal one that
\[
         A\le H,\qquad x\ge c M,\qquad 0<v\le K x .            \tag{1}
\]
At the initial vertex require the following condition only on
the label $s$.

* Each input $i$ of label $s$ either has $U_{ji,0}\ge 1/H$
  or satisfies $U_{ji,0}\le0$ and $U_{li,0}\le0$.

This initial condition holds at a mixed switch of
[the mixed-switch argument](MIXED-SWITCH-INTERVALS.md#31-keeping-the-original-large-margins-apart)
on $j$. Indeed all old active margins there exceed one,
and the grid crossing puts the partner strictly off on every
initially inactive input of label $s$. For this use of the
crossing it suffices to have $\gamma H^2\le 1/4$ and the
quiet threshold below a data constant. The crossing uses
only the marked vertex, including the inactive wrong input
near zero with the stated residual lower bound. No subsequent
opening is required in this note.

**Theorem.** There exist $\kappa,C>0$ such that, under (1)
and the initial condition, if
\[
 0<\gamma\le\kappa H^{-2},\qquad 0<\eta\le\kappa\gamma,
 \qquad \mathcal D\le\Lambda M^2,\qquad
             \mathcal B\le\kappa c^2 M^2/H^2 ,                \tag{2}
\]
then, with $F=K^2+\Lambda(H^2+c^{-2})$,
\[
\begin{split}
 \mathcal D&\le C H^2(A_n^2+F\mathcal B),\\
 A_n^2&\ge (1-C\gamma^2)M^2-C F\mathcal B .                   \tag{3}
\end{split}
\]
There is no hidden-height or logit bound. Conditions (1)
are needed through the segment. In particular the conclusion
does not control an arbitrary change of signs or an arbitrarily
large transfer of magnitude from $j$ to $l$.

Here is a more precise radial estimate. Write
\[
 p=\mathbf1_{\{j\ {\rm unmarked}\}}
                     \sum_{i:m_i>1}\beta_i m_i,\qquad
 \mathcal P=\eta\sum_{k<n}p_k,\qquad
 \mathcal V=\sum_{k<n}|\Delta(A_k^2)| .
\]
We prove for data constants $C_0,C_1\ge1$ that
\[
 \mathcal P+\mathcal V\le C_0
 \left[A_n^2-M^2+C_1(F\mathcal B+\gamma\mathcal D)\right].
                                                                  \tag{4}
\]
The right side here retains the **signed** change of $A^2$.
This distinction will give the second inequality of (3).

## 2. A fixed set of potentially wrong inputs

Let $\mathcal X$ consist of the inputs of label $s$ initially
off on $j$. These all start off on $l$. At every vertex
\[
 U_{ji}<1/(2H)\quad(i\in\mathcal X),\qquad
 U_{ji}>1/(3H)\quad(y_i=s,\ i\notin\mathcal X).                \tag{5}
\]
Indeed a crossing of the strip $[1/(3H),1/(2H)]$ in either
direction entails gate variation at least $1/(12H)$ on
steps starting in that strip. This follows from
$|\Delta U_{ji}|\le B^2\eta H\le1/(24H)$ by taking the
passage from the last visit to one side up to the first
visit to the other. In the strip the gate is deep and
$m_i\le1/2$ since $a_l$ has the opposite sign. Hence
$e_d\ge \ell^2 x^2$ there, while $|\Delta U_{ji}|\le B^2\eta x$.
This costs at least $c M\ell^2/(12 B^2 H)$ in $\mathcal B$,
excluded by (2) since $cM\le H$. The same argument handles
equality at a threshold.

In particular all inputs of $\mathcal X$ have $\beta_i\ge\ell$,
including while inactive on $j$. Whenever $j$ is unmarked,
every label-$s$ input outside $\mathcal X$ has margin above
one by (5). When $j$ is marked, (1) gives
\[
              |a\cdot g|\le C(K^2 e_d+q).                    \tag{6}
\]
If both rows are marked, $K^2$ can be omitted.

Set $S=\sqrt\Lambda H$. We shall fix a large data constant
$D_0$ below. If $\|u_{l,0}\|\le D_0 S$, then
$\sup_k\|u_{l,k}\|\le C S$. In fact for each row $h$,
\[
 \Delta(\|u_h\|^2-a_h^2)=\|\Delta u_h\|^2-\eta^2 g_h^2,\qquad
 \|\Delta u_h\|^2\le B^2\eta^2 d .                           \tag{7}
\]
Use (2) and $M\le H$. In this case (4) follows directly.
For unmarked $j$, if $l$ is also unmarked then
$a\cdot g\ge p-\gamma d$. Otherwise retain the full work
$a_l g_l\ge-C(q+e_d)$, subtract the light ($m_i>1$)
contributions of $l$ from $p$, and allow $-\gamma d$ for
nonlight contributions of $j$. The subtracted terms cost
at most $C S v\sqrt p$ by Cauchy–Schwarz and $m_i>1$.
Thus
\[
               a\cdot g\ge p/2-C(F e_d+q+\gamma d)
\]
also using (6). This pays for $p$ and the negative part
of $a\cdot g$ by summation and
$\Delta(A^2)=2\eta a\cdot g+\eta^2q$, giving (4).

In the remaining case $\|u_{l,0}\|>D_0 S$, (7) gives
$\|u_{l,k}\|\ge (D_0-2)S$ throughout. The estimates leading
to the choice of $D_0$ in this case are independent of it.

## 3. Runs of the wrong inputs on the partner

Write $W=\max_{i\in\mathcal X}z_{li}$ with empty maximum
zero. Form maximal consecutive runs of pre-steps on which
$W\ge\gamma v$. Keep only the runs reaching $W\ge2\gamma v$
at some pre-step. Throughout a kept run $l$ is marked by
(5). Off all kept runs, $W<2\gamma v$. At such a step with
$j$ unmarked,
\[
                       a\cdot g\ge p-3\gamma d .              \tag{8}
\]
For label $s$ only $\mathcal X$ can contribute negatively,
and the cost there is at most $2\gamma v^2 R_l$. For label
$-s$ a negative contribution requires a shallow gate on
$j$, costing at most $\gamma x^2 R_j$ in total. Use (6)
off the runs if $j$ is marked.

For each kept run $[b,e)$, $b>0$ since $W_0=0$. We need
\[
            \sum_{\rm kept} W_b^2\le C\mathcal B.              \tag{9}
\]
By the preceding pre-step and the gate increment bound,
$W_b\le(\gamma+B^2\eta)v_{b-1}\le1.01\gamma v_{b-1}$.
If $W_b>1.25\gamma v_b$, then
$W_b^2\le C\gamma^2\eta^2 q_{b-1}$. Otherwise let $r$ be
the first pre-step in the run with $W_r\ge2\gamma v_r$.
If $v$ leaves $[3v_b/4,5v_b/4]$ by $r$, then
$v_b^2\le C\sum_{b\le k<r}\eta(v_k^2+q_k)$ by variation
of $v^2$. Otherwise $W_r-W_b\ge\gamma v_b/4$, so
$\gamma v_b^2\le C\sum_{b\le k<r}\eta v_k^2$ by
$|\Delta W|\le B^2\eta v$ and comparability. Since $l$
is marked on each run these bounds sum to (9).

On a kept run designate a step as good when $j$ is
unmarked. Retain the following terms in $\Delta u_l$
on good steps only.

* Take all active gates on $l$ from $\mathcal X$.
* Take the active gates on $l$ of label $-s$ for which
  $j$ is off.

Write their total increment and the remainder as
\[
 p_k^u=\sum_i b_{ik}\epsilon_i x_i,\qquad
 b_{ik}=\eta v_k\beta_{i,k}\mathbf1_{\{\text{retained}\}},
 \quad \epsilon_i=-s y_i,\qquad
 e_k^u=\Delta u_{l,k}-p_k^u .
\]
In particular $p_k^u=0$ on a step that is not good.
With $E_{b,e}=\sum_{b\le k<e}\|e_k^u\|$, we have
\[
                 \sum_{\rm kept} E_{b,e}^2
                                      \le C\Lambda\mathcal B/c^2 .
                                                                  \tag{10}
\]
Indeed every omitted active input on a good step is active
on $j$ by (5), so $\|e_k^u\|\le B\eta v R_j$ there.
The sum of squares of these run lengths is bounded by
$C(\sum_{\rm kept}\eta v^2)(\sum\eta R_j^2)$, at most
$C\mathcal B\mathcal D/(cM)^2$ by the mark on $l$.
On other steps of the runs both rows are marked. Their
total omitted length is at most $C\mathcal B/(cM)$, since
$v\le(v^2+x^2)/(cM)$. Squaring and using (2) gives (10).
In particular $E_{b,e}\le C S$ on each run.

## 4. Signed and absolute work on a kept run

We detail the perturbation of the
[large-row argument](CORRECT-ONLY-LARGE-ROW.md#2-initially-negative-correct-inputs),
since the retained sets can vary and gate heights are
unrestricted. On a prefix $[b,t)$ of a kept run put
\[
\begin{gathered}
 V=\sum_{k,i} b_{ik},\qquad E=E_{b,e},\qquad
 T=\sum_k u_{l,k}\cdot p_k^u,\qquad
 T_{\rm abs}=\sum_{k,i} b_{ik} z_{li,k},\\
 P_0=\sum_{k,i}b_{ik}[\epsilon_i U_{li,b}]_+,\qquad
 N_0=\sum_{k,i}b_{ik}[-\epsilon_i U_{li,b}]_+ .
\end{gathered}
\]
Unless indicated, sums in this section are over that prefix.
There are data constants $c_1,C_2>0$ such that
\[
 T\ge c_1(P_0+V^2+T_{\rm abs})
               -C_2(W_b^2+E^2+\eta^2\sum_k d_k).             \tag{11}
\]

First, expansion about $u_{l,b}$ gives
\[
 T\ge P_0-N_0+V^2/4-C\eta^2\sum_k d_k-B E V .
                                                                  \tag{12}
\]
Indeed the sum of the pairings with previous retained
increments is half the squared norm of their total minus
half the sum of their squared norms. The separator
$-s(0,-1,1)$ bounds the norm of the total below by
$V/\sqrt2$. Previous errors cost at most $B E V$.
Also the displacement on the prefix is at most $B V+E$,
so
\[
            T_{\rm abs}\le P_0+N_0+B(BV+E)V .                 \tag{13}
\]

Temporarily stop at the first vertex with $V\ge D_1 S$,
or the run end, where $D_1\ge1$ is fixed below. Thus
$V\le(D_1+1)S$ as a step adds at most $\eta H$. Fix
$J$ sufficiently large after $D_1$. Call an input near
if $|U_{li,b}|\le J S$. All initially negative inputs
used in the prefix are near because of the displacement
bound and (10). The same is true of a maximizer $k_0$
of $W_b>0$, since $W_b\le1.01\gamma H$. All near inputs
are collinear in the $(p,c)$ plane for $D_0$ sufficiently
large after $J$. Otherwise three linearly independent
input vectors would bound $\|u_{l,b}\|$ by a fixed
data multiple of $J S$ by finiteness of the possible bases.

Retained wrong gates on $l$ are in $\mathcal X$ and
contribute at most $W_b V$ to $N_0$. Consider near correct
points for $l$, of label $-s$. If some such point $z$
has $U_{lz,b}\ge0$, every other such point $w$ has the
form $w=k_0+\lambda(z-k_0)$ in planar coordinates, with
$0<\lambda\le C$ by the affine label functional and
finiteness. Thus $U_{lw,b}\ge-C W_b$. Otherwise take
the first use of any near correct point $z$ in the
retained increments, if any. Until its pre-step the
retained wrong terms only decrease its gate, by positive
input inner products, and all earlier retained correct
terms have initial heights above $J S$. Their total mass
is at most $P_0/(J S)$. Hence
\[
              |U_{lz,b}|\le B^2 P_0/(J S)+B E .
\]
Now use $k_0,z$ and collinearity to bound all the other
near correct initial heights. If no such point is used
they contribute nothing. In every case,
\[
                N_0\le C(W_b+E)V+C P_0 V/(J S).
\]
The constants in this inequality are independent of
$D_0,D_1,J$. Choose $J$ large enough that the last term
is at most $P_0/4$. Using Young's inequality in (12)
and (13) gives (11) up to the stop, with constants
independent of $D_0,D_1,J$.

To remove the stop, decompose each good step's
$\eta a\cdot g$ into the retained pairing and the rest.
The latter includes the nonnegative row-$j$ terms on
$\mathcal X$, full light margins outside $\mathcal X$
apart from exclusive correct terms already retained on
$l$, and nonlight terms of label $-s$ active on $j$.
The only possible negative remainder costs at most
$\eta\gamma d$ by shallowness on $j$. On other steps of
the run both rows are marked. Consequently
\[
       T\le (A_t^2-A_b^2)/2+C\mathcal B+\gamma\mathcal D
                                                     \le C S^2 .
\]
In (11) the error is also at most $C S^2$ by (2), (10)
and $W_b\le1.01\gamma H$. Thus $V\le C S$ up to the
stop, with a constant independent of $D_1$. Choose
$D_1$ larger, then $J$, then $D_0$ in that order. This
proves (11) on every prefix and in particular on the
whole run.

## 5. Radial accounting

Write $w=a\cdot g$. On each kept run sum the decomposition
just used. On good steps the positive light terms in $p$
are either in the remainder or are retained positive terms
on $l$ with $j$ off. On those steps $[-\eta w]_+$ is
bounded by the absolute retained work at the step plus
$\eta\gamma d$. On other steps $p=0$ and both rows are
marked. It follows from (11) that for a data constant
$c_2>0$,
\[
 \sum_{b\le k<e}\eta w_k
 \ \ge\ c_2\sum_{b\le k<e}\eta(p_k+[-w_k]_+)
   -C\left[W_b^2+E_{b,e}^2+
        \sum_{b\le k<e}\eta(q_k+e_{d,k}+\gamma d_k)\right].
\]
Here $\eta\le\gamma$ handles the squared hidden increments.
Off the kept runs use (6), (8). Summing with (9), (10)
gives the same lower bound over the whole segment with
total error at most $C(F\mathcal B+\gamma\mathcal D)$.
Finally
\[
 \mathcal V\le A_n^2-M^2+4\eta\sum_{k<n}[-w_k]_+,\qquad
             2\eta\sum_{k<n}w_k\le A_n^2-M^2 .
\]
These prove (4), increasing the constant inside the brackets
if needed. In particular the estimate does not infer an
absolute work bound just from a lower bound on signed work.
The $T_{\rm abs}$ term in (11) pays for the negative variation.

## 6. From radial variation to both hidden rows

First observe that
\[
     \mathcal D^\circ:=\eta\sum_{k,h} a_{h,k}^2 r^d_{h,k}
                    \le C K^2\mathcal B+H^2\mathcal P .       \tag{14}
\]
When $j$ is marked, both squared readouts are paid by
$C K^2e_d$. Otherwise marked rows cost $C e_d$ and all
deep terms on unmarked rows are light. This also gives
the following rule for either target row $h$. Call a
pre-step admissible for that target if $j$ and $h$ are
both unmarked. At inadmissible steps,
\[
                   |a_h g_h|\le C(q+K^2e_d).                 \tag{15}
\]

Use the individual bands of
[the weighted-height proof](WEIGHTED-HEIGHT-DRIFT.md#3-paying-for-upward-changes-of-a-single-readout).
On each row start at magnitude $m>0$ and include the
first step exiting $[m/2,2m]$, or stop at the horizon.
Restart at the exit vertex if there are steps left.
Let $Z$ sum the starting squares $m^2$ over both rows.
As in that proof,
\[
                 \mathcal D\le C(\mathcal D^\circ+\gamma Z).
                                                                  \tag{16}
\]
Indeed at the two ends of every step using a shallow gate
on this row its signed height is bounded in absolute value
by $C\gamma m$ since $\eta\le\gamma$. The
[small-functional displacement estimate](POLYNOMIAL-CAP-DRIFT.md#1-displacement-from-small-active-heights)
applied to these terms bounds the displacement over the
band by $C(\gamma m+\sum\eta |a_h|r_h^d)$. The separator
and fixed sign bound $\sum\eta |a_h| R_h$ by $\sqrt2$
times that displacement. Multiply by $2m$ and sum.

We use a variant of
[the two-row upward-exit bound](TWO-INPUT-OVERLAP.md)
without a restriction on margin crossings. We claim
\[
             Z\le C(M^2+\mathcal V+\mathcal D+
                                K^2\mathcal B+H^2\mathcal P). \tag{17}
\]
Consider a completed upward exit on target $h$. Write
$X=|a_h|$, $Y$ for the partner's magnitude, and use
subscript zero locally for the band start. Its starting
square $m^2$ is paid by $C\eta^2\sum_{\rm band} q$ if any
vector jump is at least $m/100$. We can otherwise assume,
for a sufficiently small data constant $\mu>0$,
\[
   \sum_{\rm band}|\Delta(A^2)|<\mu m^2,\qquad
                      \eta\sum_{\rm band}d<\mu m^2 ,
\]
since failure pays the square in (17).

Through the first crossing of $5m/3$ we have $Y\ge c_3Y_0$
for a data constant $c_3>0$. Indeed $Y_0^2\ge (3-\mu)m^2$
by the exit and
$Y^2\ge Y_0^2-((5/3+1/100)^2-1+\mu)m^2$ through that
crossing. Also $Y\le C Y_0$. Over that prefix the gate
variation on $h$ is at most $C\mu m$ and that on the
partner is at most $C\mu m^2/Y_0$ by the second small
sum and the lower magnitude bounds.

There is an admissible pre-step $b$ before the first crossing
of $1.1m$ or else (15) and the squared readout identity
pay $m^2$ from $C\eta\sum_{\rm band}(q+K^2 e_d)$.
Fix such a $b$ when it exists. Take the last crossing
up to $4m/3$ before the first crossing of $5m/3$. Use the
pre-steps starting at the state just reached at $4m/3$
and ending just before the state at $5m/3$. They have
$X\ge4m/3$ and $Y\le Y_b$ by the small variation of $A^2$,
and the squared target magnitude increases by at least
a data multiple of $m^2$ over them.

Use (15) on inadmissible steps here. On admissible
steps it suffices to bound the positive terms in $a_h g_h$.
The shallow terms cost at most $\gamma d$. Deep terms are
light and those of height at most $2H$ cost at most
$2H^2p$ in total. If a correct gate has height $z>2H$,
it already had height above $H$ at $b$, hence was deep
and light there. Writing $z'$ for the partner height
at the current pre-step, the opposite signs imply
$X_b z_b\ge Y_b z'_b$. Thus its present margin satisfies
\[
       Xz-Yz'\ge (X-X_b)z-C\mu m^2\ge c_4 X z
\]
by the two gate-variation estimates, $X_b\le1.1m$,
$X\ge4m/3$, $z>2H\ge2m$ and small $\mu$. This bounds
the contribution by a data multiple of $p$. Only the
two admissible times were compared, with no condition
on intervening margin crossings.

This pays every upward starting square by the sums in
(17) restricted to its band, using the squared readout
identity again. On a downward exit the next starting
square is at most $m^2/4$, and after an upward exit it is
at most $8m^2+2\eta^2 q_{\rm last}$. Summing over
successive starts leaves at most $Z/4$ to absorb. Each
row's bands are disjoint in steps. This proves (17).

Combining (14), (16), (17) and absorbing $C\gamma\mathcal D$
gives
\[
       \mathcal D\le C(K^2\mathcal B+
                     H^2(\mathcal P+\mathcal V)+\gamma M^2).
\]
Insert (4). For sufficiently small $\kappa$ the term
$C H^2\gamma\mathcal D$ is absorbed. Dropping the
negative $-M^2$ inside (4) then gives
\[
        \mathcal D\le C H^2(A_n^2+F\mathcal B)+C\gamma M^2 .
\]
Also (4) itself gives
$M^2\le A_n^2+C(F\mathcal B+\gamma\mathcal D)$.
Use this in the last display and absorb again. This proves
the first bound of (3). To obtain the sharper coefficient
in its second bound, retain the signed change instead:
\[
 \mathcal D\le C_5 H^2(A_n^2-M^2)
                     +C_6 H^2 F\mathcal B+C_6\gamma M^2 .
\]
Here $C_5>0$ is the actual coefficient after substitution
and division by the positive absorption factor, uniformly
bounded above and below. Substitute this upper bound into
$M^2\le A_n^2+C(F\mathcal B+\gamma\mathcal D)$ and divide
by $1+C C_5\gamma H^2$. This gives the second bound of
(3) and completes the proof.

The estimates use only polynomial dependence on the
displayed parameters. They do not supply (1) at later
times from the initial switch alone, or a bound through
arbitrary subsequent switches of the readouts.

## 7. Finite checks

Run `python -B verify_o8_mixed_switch_radial.py`. The exact
tests include 1,278 oriented collinear triples, 1,260
retained-work identities (454 with negative signed work),
21 entry comparisons and 24 substitutions retaining the
signed radius change. The perturbed vectors in the algebra
checks are constructed directly. No occurrence frequency of
the required logistic segments is inferred from them.
