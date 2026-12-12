# O8 — hidden displacement and the cost of a return to the same row

Use the simultaneous update and notation of
[the two-event estimate](CANCELLATION-AND-SWITCHES.md), with
two survivors and no finite-time readout zeros. There is no
bound on either positive or negative hidden gates. Put
\[
 A=\|a\|,\qquad q=\|g\|^2,\qquad
 d=\sum_j a_j^2 R_j,\qquad d_2=\sum_j a_j^2 R_j^2,\qquad
 I=\sum_j\|u_j\|^2-A^2 .
\]
Here $U_{ji}=u_j\cdot x_i$ is signed, $z_{ji}=[U_{ji}]_+$,
$m_i=y_i\sum_j a_j z_{ji}$, and
$\beta_i=\omega_i/(1+\exp m_i)$.
As before $R_j$ sums $\beta_i$ over $z_{ji}>0$,
$g_j=\sum_i y_i\beta_i z_{ji}$ and
\[
 \Delta a_j=\eta g_j,\qquad
 \Delta u_j=\eta a_j\sum_{i:z_{ji}>0}y_i\beta_i x_i .
\]
The constants can depend on $L,\varepsilon$, with $L\ge4$
and $0<\varepsilon\le1$. Put $B=2L+1$, so $\|x_i\|\le B$.
All steps below have the same fixed positive size.

**Displacement theorem.** Fix $H\ge1$, $0<c<1$ and
$\Lambda\ge1$. Suppose on a finite segment, including its
two endpoints,
\[
 \begin{gathered}
   M=A_0>0,\qquad c M\le A\le H,\qquad
   \|\Delta a_k\|\le A_k/100,\\
   \sum_{k<n}\eta(q_k+d_k)\le\Lambda,\qquad
                     m_{i,0}\ge-\Lambda\quad\text{for all }i.
 \end{gathered}                                               \tag{1}
\]
For sufficiently small step,
\[
          \max_{k\le n}\|u_{j,k}-u_{j,0}\|
                          \le C/|a_{j,0}| \qquad (j=1,2).   \tag{2}
\]
The upper step bound and $C$ may depend on $H,c,\Lambda$
and the data. They are independent of $M$, gate
heights, initial negative depths and the duration. Signs
may change. This is a bound on displacement, not total
variation.

**Application.** For bounded readouts the alternation count
can be reduced to two kinds of returns. A return starts
at a switch mark and goes to the next cancellation mark in
the sense specified in §4. Only returns with at least one
of the following properties need be counted.

* The switch row has no wrong gate at or above a small threshold
  proportional to its own readout magnitude.
* The cancellation occurs on a different row.

In particular recurring switches with a substantial active
wrong gate followed by cancellations on that same row cannot
by themselves sustain nonconvergence. The application does
not require a lower bound on the joint readout, small
relative jumps or bounded total energy. It leaves switches
with only shallow wrong gates and changes of row open.

## 1. A projected estimate for perturbed steps

We first give a displacement lemma in any fixed dimension.
Suppose
\[
          u_{k+1}=u_k+v_k+e_k,\qquad
          v_k\in\operatorname{span}\{x_i:i\in S_k\},
\]
where the inputs come from a fixed finite set. Each input
in $S_k$ has $u_k\cdot x_i>0$ and $u_0\cdot x_i\le D$.
Suppose also
\[
    \sum\|e_k\|\le D,\qquad
    \sum\|v_k\|^2\le C_0 D^2,\qquad
    \sum_{k<l} u_k\cdot v_k\le C_0 D^2\quad(0\le l\le n).
\]
Then
\[
                    \max_{k\le n}\|u_k-u_0\|\le C_1 D          \tag{3}
\]
with $C_1$ depending only on $C_0$ and the input set.

Indeed until the used inputs enlarge their span $V$, all
steps since time zero have $v_k\in V$. Project onto $V$
by $P$. If $\|Pu_0\|\le C_2 D$, then for each such prefix,
with $R=\max\|P u_k\|$ on the prefix including the endpoint,
\[
              R^2\le C_2^2 D^2+2 C_0 D^2+2RD+
                                           (2 C_0+2)D^2.
\]
This follows by expanding each projected square up to the
maximizing state. Hence $R\le C_3 D$. Outside $V$ the
displacement costs only the errors. When the next active
input $x$ enlarges $V$, its initial functional is bounded
above by $D$ and below by minus $\|x\|$ times the displacement
so far. The new orthogonal coordinate of $u_0$ in the
enlarged span is
$(u_0\cdot x-Pu_0\cdot x)/\|(1-P)x\|$. The nonzero
denominators are bounded away from zero by finiteness.
Insert simultaneous new inputs in any order. Starting at
dimension zero, only a bounded number of enlargements
is needed for (3).
We have only used the upper bound on the **signed** radial
sums over all prefixes.

## 2. Separating the initially large gates

First prove (2) in either of two situations. Designate
working rows $J$ and let $\alpha=a_0$,
$\alpha_*=\min_{j\in J}|\alpha_j|$.

1. Both rows work and $|\alpha_j|\ge\|\alpha\|/4$ on each.
   In this case allow $\alpha$ to have any norm between
   $cM$ and $H$ and allow the starting margin bound
   $m_{i,0}\ge-C_3\|\alpha\|/M$ for any fixed $C_3$.
   Use $M$ as a lower scale throughout, including when we
   reset to a suffix below.
2. Just one row works. The other has readout magnitude at
   least $c M/8$ throughout the segment. Keep the original
   initial conditions in (1).

In the second situation the nonworking row has total hidden
variation at most $C/M$ by (1). In both situations
$|\alpha_j|\le C\alpha_*$ for $j\in J$. We prove a
displacement bound $C/M$ for the working rows in case 1
and $C/\alpha_*$ for the working row in case 2.

At each step keep only **exclusive** activations of working
rows, meaning the input is active on the working row and
inactive on its partner. Call the remaining active inputs
omitted. Their residual sum $R_o$ satisfies
\[
                        \sum\eta R_o\le C/M^2                      \tag{4}
\]
because each omitted input is active on a row of magnitude
at least $cM/8$. Their hidden increments therefore have
total norm at most $C/M$ by Cauchy–Schwarz with (1), since
the squared readout weighted sum on the omitted inputs is
at most $d$. Their total negative contribution
to the readout radial sum on every prefix is bounded in
absolute value by $C/M^2$. Indeed if any omitted margin
is negative then $R_o\ge\omega_*/2$, and at any one step
\[
      \sum_i\beta_i[-m_i]_+\le 1/e+ A\sqrt q
\]
by the scalar pairing $a\cdot g=\sum_i\beta_i m_i$ and
$\sum_i\beta_i[m_i]_+\le1/e$. Apply (4), Cauchy–Schwarz
and (1) on the steps with such a negative margin.

In this section use $C$ for constants depending only on
the data, $H,c,\Lambda,C_3$, independently of the auxiliary
constants $K,R$ below, and $C_K$ when dependence on $K$
is allowed. We will first choose $K$ large, then $R$ much
larger. Choose $D_0=C_4/M$ in case 1 and
$D_0=C_4/\alpha_*$ in case 2, with $C_4$ large enough
that $D_0\ge1$ and the omitted variation bound $C/M$
is at most $D_0/2$. For some
\[
             D\in \{D_0,RD_0,\ldots,R^{2L^2}D_0\}
\]
no initial activation of a working row lies strictly between
$D$ and $RD$. The open gaps are disjoint and there are
at most $2L^2$ initial activations. Call the gates at or
below $D$ small and those at or above $RD$ large, using
these fixed memberships throughout.

Stop at the first state where a working row has moved at
least $KD$, or use the horizon if no such state exists.
All working rows have moved at most $(K+1)D$ including
the last step because each step has size at most $B\eta H$.
Take $\eta$ sufficiently small. In particular throughout,
a large gate is at least $RD/2$ for sufficiently large $R$
depending on $K$. The reference readout evaluated at the
current activations obeys
\[
            y_i\sum_j\alpha_j z_{ji}\ge -C_K\alpha_*D .        \tag{5}
\]
In case 1 the initial lower bound costs $C_3\|\alpha\|/M\le C\alpha_* D$ and the gate variations cost at most
$C_K\alpha_* D$. In case 2 the reference contribution of
the nonworking row changes by at most $C M/M=C$, and
$1\le C\alpha_*D$. This proves (5) in both cases.
Thus at every large exclusive activation the reference
contribution is **positive**, since otherwise it would
be at most $-\alpha_*RD/2$.

Write
\[
   Z=\sum_{\text{large exclusive}}\beta_i z_{ji}
\]
at a pre-step state, with the unique working row $j$ of
each such input understood. If any such activation has
negative actual margin, then $Z\ge\omega_* RD/4$ and
\[
                \alpha_* Z\le \alpha\cdot g+C_K\alpha_*D
                                       \le \|\alpha\|\sqrt q+C_K\alpha_*D.
\]
Taking $R$ sufficiently large gives $Z\le2\|\alpha\|\sqrt q/\alpha_*$
on these steps. Consequently on every prefix,
\[
 \sum \eta\sum_{\text{large exclusive}}\beta_i[-m_i]_+
     \le C\frac{\|\alpha\|}{\alpha_*}
             \sum_{j\in J}\sum_{\text{wrong large on }j}
                                   \eta |a_j|\sqrt q
     \le C\frac{\|\alpha\|}{\alpha_*}\le C D^2 .                      \tag{6}
\]
The inner time sum on row $j$ uses steps with a wrong
large exclusive activation on that row, hence $R_j\ge
\omega_*/2$. The middle inequality is Cauchy–Schwarz
with (1). No smallness of the step depending on the large
heights was used.

## 3. Closing the displacement estimate

On the stopped segment let $v_{j,k}$ consist of the small
exclusive increments of a working row. Write $e_{j,k}$ for
the other increments. Let $L_0$ denote the total variation
cost of the large exclusive terms, using the upper bound
\[
              L_0=B\sum\eta\sum_{\text{large exclusive}}
                                                     |a_j|\beta_i.
\]
We have $\sum_{j,k}\|e_{j,k}\|\le C/M+L_0$. Let $P_j$ project
onto the span of all small inputs used in $v_{j,k}$ through
the stopped segment. Each such input has initial signed
height at most $D$ and at least $-B(K+1)D$, by its
activation and the displacement bound at the stop.
Finiteness of the possible bases gives
$\|P_j u_{j,k}\|\le C_K D$ throughout. The projected square
identity gives the **lower** bound on each prefix
\[
       \sum_{j,k}\!u_{j,k}\cdot v_{j,k}
                    \ge -C_K(D^2+D L_0),                      \tag{7}
\]
where the sum here is over working rows and that prefix.
Indeed the cross term with $e$ costs at most
$C_KD(C/M+L_0)$ and the sum of squared projected increments
is at most $B^2\eta^2\sum d\le C$ by (1).

The total radial sum $\sum\eta\,a\cdot g$ on any prefix
is at most $H^2/2$ by the readout square identity. It is
the sum of the omitted terms, the small exclusive terms
(which are the left side of (7)), and the large exclusive
terms. Using the negative-part bounds after (4) and in
(6), and using (7), gives
\[
  L_0\le\frac{2B}{R D}
               \sum\eta\sum_{\text{large exclusive}}\beta_i|m_i|
                \le \frac{C_K}{R}(D+L_0).
\]
Thus by increasing $R$ after fixing $K$, take $L_0\le D/2$.
The errors in (3) now cost at most $D$.

To apply (3), stack the working rows in **one** Euclidean
space, extending each input by zero in every other row.
Then $\sum_k\|v_k\|^2\le B^2\eta^2\sum d\le C D^2$.
The upper bound on the joint radial sum of the small terms
is at most $C D^2$ on every prefix by the readout square
identity and (4), (6). This bound is independent of $K$
and $R$. There is no need to bound the separate radial sums
from above, which could lose the cancellation between
rows. Thus (3) gives displacement at most $C_1 D$ for
the stacked vector. Choose $K>C_1+1$ first, then $R$
as required above. A stop by reaching $KD$ is impossible.
Since $D\le R^{2L^2}D_0$ this proves both special estimates.

For the general case split at the first pre-step where
both magnitudes exceed $A_k/4$ and $\sqrt{q_k}\le C_5/M$,
with $C_5$ large depending on $c,\Lambda$. On the prefix
up to and including that state, or the whole segment if
it never occurs, the row initially larger in magnitude
stays above $A_k/8$. Otherwise its ratio to $A_k$ in
absolute value must pass from $1/2$ down to $1/4$.
The change per step in this ratio is at most
$2\|\Delta a_k\|/A_k\le1/50$. Between its last state at
or above $1/2$ and the first at or below $1/4$, the
intervening pre-steps have both magnitudes above $A_k/4$.
The sum of the ratio changes in absolute value on these
intervening steps before the split is at most
$2\sum\eta q/(c C_5)\le 2\Lambda/(c C_5)$, too small for
the passage even allowing the first jump. This argument
allows the split to be time zero.

Use situation 2 on the prefix, keeping the initially larger
row as the nonworking one. If there is a suffix, it starts
with comparable readouts and with each margin at least
$-(1/e+C_5 A_k/M)/\omega_*$. Indeed for a negative
margin $-x$ on input $i$, $x/(1+e^{-x})\ge x-1/e$.
Bound the positive contributions from the other inputs
by $(1-\omega_i)/e$ and use $a\cdot g\ge-C_5 A_k/M$.
This fits situation 1 since $A_k\ge cM$.
The additional displacement is $O(1/M)$ for each row.
Since $|a_{j,0}|\le M$, this proves (2).

## 4. Two thresholds and a transition estimate

Fix $H\ge1$, $K_0\ge1$, and choose $\gamma>0$ small as in
[§2 of the two-event estimate](CANCELLATION-AND-SWITCHES.md#2-an-interval-without-cancellation-marks).
Keep its cancellation threshold $t_c$ fixed and sufficiently
small. We will decrease the **switch** threshold $t_s\le t_c$
independently. In detail mark the following events.

* **C.** On row $j$ with partner $l$, $|a_j|>K_0|a_l|$,
  $R_j<t_c$, some wrong gate is at least $2\gamma |a_j|$,
  and $l$ activates an input correct for $j$ with margin
  at most one. Wrong means $y_i a_j<0$ and correct means
  $y_i a_j>0$.
* **S.** On row $j$, $R_j<t_s$, a correct input is active,
  and a wrong input $k$ satisfies
  \[
    |U_{jk}|\le\gamma |a_j|,\qquad
             \beta_k\ge R_j/(64 B^2 L^2).
  \]
  The bit of this gate changes within $2T+1$ steps, counting
  the present step. Use $T$ of the two-event estimate at
  threshold $t_s$.

The symbol C for a mark is distinct from constants in
inequalities. Fix a choice of row on a switch mark
if needed. The carrier of C is unique. The two types are
disjoint by the crossing argument in §1 of that proof. Work with the
ordered list of marks up to a chosen horizon, allowing
the usual restriction of the switch test to that horizon.
A **return** is a consecutive S,C pair in this list, at
times $s<v$.

We first show an exclusion depending on a fixed $L_0>0$.
For sufficiently small $t_s$ and then sufficiently small step,
no return satisfies all of
\[
 \begin{gathered}
  \text{same row at both marks, and at S a wrong gate
                     at least }2\gamma |a_j|,\\
  A_s/2\le A_k\le H\quad(s\le k\le v),\qquad
  \|\Delta a_k\|\le A_k/100\quad (s\le k<v),\\
            \sum_{s\le k<v}\eta(q_k+d_k)\le L_0 .
 \end{gathered}                                              \tag{8}
\]

To see this let $\alpha=a_s$ and call $j$ the switch row.
Orient labels by its readout sign at $s$. Let $P,N$ be
the active correct and wrong nearest-diagonal points from
[the planar crossing](CANCELLATION-AND-SWITCHES.md#1-a-crossing-of-two-segments-in-the-training-grid).
Write $m$ for the least margin active on $j$ at $s$. Then
$m>\log(\omega_*/t_s-1)$, and the partner has opposite sign.
In fact for some fixed $c_L>0$ the partner obeys
\[
   |\alpha_l| U_{lx,s}<-c_L m \quad
         \text{on every correct point $x$ inactive on $j$}.     \tag{9}
\]
Here correct still refers to $j$. We justify this stronger
form of the crossing. In that proof the affine function
$W=|\alpha_j| U_j-|\alpha_l| U_l$ has $W(P)\ge m$ and
$W(N)\le-m$. If (9) fails then $W(x)\le c_Lm$ for some
such $x$. Intersect $[P,k]$ and $[N,x]$ using the marked
wrong gate $k$. The coefficients there satisfy
$0<\lambda\le1,\ 0\le\mu\le1,\ \lambda+\mu\ge1$, and
\[
 (1-\lambda)W(k)\le
                    -(\lambda+\mu-c_L(1-\mu))m .
\]
The case $\lambda=1$ is impossible. For all the remaining
finitely many choices select $c_L$ small enough that
$(\lambda+\mu-c_L(1-\mu))/(1-\lambda)>1+c_L$.
Then $m_k\ge(1+c_L)m-\gamma H^2$ by the near-zero
condition on $k$, contradicting the residual lower bound
of S when $t_s$ is small. This proves (9).

Every initial margin at $s$ is nonnegative. On correct points
outside the switch row both gates are off by (9), and on
wrong points outside it the partner has the correct sign.
Thus apply (2) starting at $s$, with $M=A_s$, $c=1/2$
and $\Lambda=\max(1,L_0)$. In particular the logits
of the fixed reference readout $\alpha$ vary by at most
a fixed constant on $[s,v]$. For sufficiently large $m$,
every initially active correct point on $j$ stays active
since $|\alpha_j|z_{ji,s}\ge m$. Every initially inactive
correct point on $j$ stays inactive on $l$ by (9).

The signs at C must agree with those at S. Indeed throughout
the interval the reference margins at both $P,N$ are
at least $m/2$, and at all points at least $-C$.
Whenever the current signs differ from the reference on
one or both rows, one of $P,N$ has current margin at most
zero. For equal current signs this follows from the two
labels. For both signs reversed, the reference inequalities
are
\[
  |\alpha_j|z_{jP}>|\alpha_l|z_{lP},\qquad
  |\alpha_j|z_{jN}<|\alpha_l|z_{lN} .
\]
Both strict inequalities in the reverse direction with
new positive coefficients are impossible by multiplication.
Consequently $\alpha\cdot g\ge\omega_*m/4-C$ at every
pre-step with discrepant signs, and $\|g\|\ge c' m/A_s$.
Suppose the two signs were both reversed at $v$. Take
the last state $b<v$ at which both signs agreed with their
initial choices. Total readout variation on $[b+1,v)$
is at most $L_0 A_s/(c'm)$ by (8). The jump from $b$
to $b+1$ costs at most $A_b/100$. But the distance from
$a_b$ to the reversed $a_v$ is at least $A_b\ge A_s/2$.
This is impossible for sufficiently large $m$.
The signs at C are opposite to each other by
its high margin on a wrong activation, proving the claim.

Finally a cancellation on $j$ requires an input correct for
$j$ active on $l$ but inactive on $j$, since its margin is at
most one. We just excluded such an input. This proves (8)'s
impossibility.

## 5. Estimates retaining the actual endpoint magnitudes

For bounded readouts and sufficiently small $t_s$ and
step we claim
\[
           I_n+c'\eta^2\sum_{k<n}(q_k+d_{2,k})
            \le I_0+C\eta\left(1+\sum_{\rm remaining} A_s^2\right).
                                                                  \tag{10}
\]
The sum counts only returns $(s,v)$ on different
rows or with all wrong gates of the switch row strictly
below $2\gamma |a_j|$ at $s$. In particular there is no
fixed positive lower readout cutoff in this count.

We first prove estimates on an individual piece with endpoints
$l,r$. Put $Q=\sum q$, $D=\sum d$, $D_2=\sum d_2$ and
$W^-=\sum[-a\cdot g]_+$ over this piece. For all pieces
use the **same** bounded envelope
$P=\max_{\|b\|\le H}(G(b,u)-\lambda\|b-a\|^2/2)$ with
$G$ the improvement over loss $\log 2$. Write
$\mathcal U=I-J\eta P$ for a constant $J\ge1$. By
[the envelope comparison](CANCELED-WRONG-GATES.md#4-combining-the-estimates)
and $\|\Delta u\|\le B\eta\sqrt{d_2}$,
\[
 \frac{\mathcal U-\mathcal U'}{\eta^2}\ge
         3q/4-C_2 d_2 +J\eta^{-1}\sum_j W_j ,
 \qquad W_j=a_j\sum_i y_i\beta_i(z_{ji}'-z_{ji}).
\]
Here $C_2$ depends only on the data. Fix $J$ as below before
taking $\lambda$ sufficiently large and the step small.

We will obtain the following bounds for
$(\mathcal U_l-\mathcal U_r)/\eta^2$:
\[
 \begin{array}{ll}
       Q/2+D+L_* W^- -C_e A_r^2/\eta-C_*(A_l^2+A_r^2)
                                      &\text{without C},\\
       Q/2+D_2-C_*(A_l^2+A_r^2)       &\text{without S}.
 \end{array}                                                    \tag{11}
\]
Here $C_e$ can be fixed **before** taking $L_*$ arbitrarily
large. Both are fixed before choosing $\gamma,t_c,t_s$.
The constants denoted $C_*$ may depend on all these cutoffs
but are independent of the step after its upper bound is set.

### 5.1. The residual estimate with endpoint terms

Use the notation $\Gamma,\delta,\epsilon,d^\circ,d^*,X^0,b$
of [the cancellation proof, §§1–2](CANCELED-WRONG-GATES.md#1-paying-individual-amplitude-exits).
For a small fixed $\alpha>0$ its (6) can be sharpened to
\[
 D\le\alpha Q+C_a A_r^2/\eta+C_b\mathcal D,\qquad
 \mathcal D=\sum(d^*+X^0).
\]
Here $C_a$ is independent of the subsequent small choices
of $\delta,\epsilon$. Indeed in its (4) replace $H^2/\eta$
inside the parenthesis by $4A_r^2/\eta$. Only the final
incomplete magnitude bands use that term, and their starting
magnitudes are at most twice the corresponding final ones.
In its (5) use $\sum a\cdot g\le A_r^2/(2\eta)$, so
\[
 \begin{split}
 \sum b&\le A_r^2/(2\eta)+C(D+Q+\mathcal D),\\
 c_0\sum d^\circ&\le A_r^2/(2\eta)+2\delta D+\epsilon Q
                               +C_{\epsilon}\mathcal D,
                \qquad c_0=\min(\Gamma,H^{-2}).
 \end{split}
\]
First fix $\Gamma$ sufficiently small depending on
$\alpha,H,K_0$ and the data. Then take $\delta,\epsilon$
sufficiently small, absorbing at most $D/2$ as there.
Thus $C_a$ can be chosen independently of $\delta,\epsilon$,
whereas $C_b$ may depend on them. Also the pointwise first
line of that (5) gives
\[
           W^-\le 2\delta D+\epsilon Q+C_{\epsilon}\mathcal D .
\]

### 5.2. Hidden gains and choice of constants

For a no-C piece the strengthened transfer in
[§2 of the two-event proof](CANCELLATION-AND-SWITCHES.md#2-an-interval-without-cancellation-marks)
gives
\[
          \sum W_j/\eta\ge c_1\mathcal D-\xi(Q+D)
                                       -C_\xi(A_l^2+A_r^2).
\]
For a no-S piece use (5) and (6) of
[§3 there](CANCELLATION-AND-SWITCHES.md#3-an-interval-without-switch-marks)
to give
\[
 \begin{split}
 D_2&\le C D_p+\alpha Q+C(A_l^2+A_r^2),\\
 \sum W_j/\eta&\ge c_1' D_p-\xi Q-C_\xi'(A_l^2+A_r^2).
 \end{split}
\]
Here $D_p$ is the sum on the paid row-steps defined there.
These are the same bounds with the constant endpoint
remainders replaced by the indicated squares. To see
this, all such remainders come from fixed-length end pieces
or the initial $L^2+1$ steps of the deactivation comparison.
For fixed length at most $T'$ each costs, up to the fixed
coefficient,
\[
     \sum A_i^2\le 2T' A_{\rm endpoint}^2+
                                      2\eta^2(T')^2 Q .
\]
Use the appropriate endpoint and Cauchy–Schwarz on
$\Delta a=\eta g$. The second term fits an arbitrarily
small part of $\xi Q$ or $\alpha Q$ after decreasing the
step bound. None of the constants $c_1,c_1'$ needs to
depend on $\xi$.

Choose $\alpha$ with $(C_2+2)\alpha\le1/16$. Take
$C_e=(C_2+2)C_a$, then fix $L_*$ as large as desired.
Take $\delta,\epsilon$ in §5.1 small enough also to have
$2L_*\delta,L_*\epsilon\le1/16$. Fix $\gamma$ as in §4,
including $\gamma<\delta\ell/8$, where
$\ell=\omega_* /(1+e)$, and fix $t_c$.
For any sufficiently small $t_s$ choose $J$ so large that
$Jc_1\ge (C_2+2)C_b+L_* C_{\epsilon}$ and
$Jc_1'\ge(C_2+2)C$. Take $\xi$ with $J\xi\le1/16$.
With all parameters fixed, the envelope estimate and the
last displays prove (11). For instance, on no-C pieces,
after subtracting $L_*W^-$ the lower bound before endpoint
errors is at least
\[
      5Q/8-(C_2+1)D+(C_2+2)C_b\mathcal D .
\]
This leaves $Q/2+D-C_e A_r^2/\eta$ as required.

## 6. Choosing the cuts, including large jumps

Use one no-C piece per run of S marks, starting at its
first S and ending at a state after its last S, at or
before the next C. The intervening pieces have no S.
An initial piece before all S's or the entire interval
if there are none uses the no-S estimate. For a final
run of S marks without a following C, take the end of
the horizon. Earlier estimates requiring absence of S on
a piece hold also when only switches within that piece
are tested.

Sum (11). The squared endpoint errors with coefficient
$C_*$ can be counted at most twice at each cut. For every
no-C piece
\[
                A_l^2\le A_r^2+2\eta W^-
\]
by the exact square identity. Thus for sufficiently small
step, after allowing $O(C_* H^2)$ at the two outer
endpoints, the per-piece charges can all be included by
changing $C_e$ to $C'=C_e+1$ and $L_*$ to $L_*-1$ in
the no-C estimate. Take $L_*>2C'+2$, and use
$L_0>8 C'H^2+1$ in (8). These choices precede $t_s$.
The common potential differs from $I$ by a bounded multiple
of $\eta$, paid just once at the two outer ends.

For a run of S's let $s$ be its last mark, and $v$ the
next C. If this return belongs in the sum of (10), cut at
$r=s+1$. Its term $C'A_r^2/\eta$ in the scaled accounting
costs at most
\[
                 2C'A_s^2/\eta+2C'\eta q_s .
\]
The latter part fits in $Q/8$. For all other returns choose
the end $r$ as follows.

* If $\|\Delta a_k\|>A_k/100$ anywhere in $[s,v)$, cut
  at $k+1$. Then $A_r\le101\|\Delta a_k\|$, so the entire
  scaled term costs at most $101^2 C'\eta q_k$, again
  absorbed by $Q/8$.
* Otherwise if $A_r<A_s/2$ at some $s<r\le v$, cut there.
  Then $2\eta W^-\ge A_s^2-A_r^2\ge3 A_r^2$, so the
  negative-part term retained in (11) pays the charge.
* Otherwise cut at $v$. By (8),
  $\eta\sum_{s\le k<v}(q_k+d_k)>L_0$. Thus a quarter
  of $Q+D$ pays $C'A_r^2/\eta$.

Only one such expense is incurred per no-C piece, and the
possible last piece with no following C can use $C'H^2/\eta$
once. The remaining terms give (10) on multiplying by
$\eta^2$. In particular the bound is independent of the
number of same-row returns with a substantial wrong gate.

If the displayed sum of (10) is finite on a tail, then
$I\ge-H^2$ implies $\sum(q+d_2)<\infty$ and (10) also
bounds $I$ above. Thus the hidden vectors are bounded,
every survivor's $R_j$ is bounded away from zero on that
trajectory, and the readouts are square summable. The
[cluster-point proof](AVERAGED-LOSS-WITHOUT-A-CAP.md#5-from-square-sums-to-actual-convergence)
gives convergence to a finite balanced zero-readout
endpoint. For this conclusion use marks on the full
trajectory when restricting to finite horizons.

This does not control all returns with a different row,
or those for which the switch row has only shallow wrong
gates. In particular it is not a proof of unrestricted
bounded-readout convergence.

## 7. Finite checks

Run `python -B verify_o8_same_row_returns.py`. The script
checks the signed radial accounting and the projected
identity on finite simultaneous-update paths, including
the distinction between an omitted, small exclusive and
large exclusive contribution. A separate rational test
checks the switch geometry and the sign obstruction.
The script does not determine the step thresholds or
test an infinite sequence of returns.

Independent AI review checked the displacement estimate
and the endpoint charges. The replay included 85,188
crossing checks, 10,944 sign comparisons, 5,472 large-jump
checks and 1,386 drop comparisons.
