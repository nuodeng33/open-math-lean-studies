# O8 — small derivatives and simultaneous contacts on fixed masks

Assume the [two fixed masks](FIXED-MASK-CONES.md), on
a tail with both surviving readouts reversing infinitely
often and neither zero at finite times. Take $L\ge4$,
positive diversity and a sufficiently small fixed step.
Write $I_h$ for the mask of row $h$ and use
\[
 \begin{gathered}
 z_{hi}=[u_h\cdot x_i]_+,\qquad m_i=y_i\sum_h a_h z_{hi},
 \quad \beta_i=\omega_i/(1+e^{m_i}),\qquad
 g_h=\sum_i y_i\beta_i z_{hi},\\
 R_h=\sum_{i\in I_h}\beta_i,\qquad
 f_h=|a_h|R_h,\qquad
 D_2(n)=\sum_{k<n,h} f_{h,k}^2 .
 \end{gathered}
\]
The weights sum to one and $\omega_*=\min_i\omega_i>0$.
The simultaneous readout update is $\Delta a_h=\eta g_h$.
The index $j$ below refers to a tested row and $l$ to its
partner. In particular the test is on both rows separately.

**Theorem.** For any fixed $\epsilon>0$, there are $c,C>0$
and a positive upper step bound depending on the data and
$\epsilon$. On every finite horizon at any sufficiently
small fixed step, except on a set of pairs $(j,k)$ of
total weight $\sum f_{j,k}^2\le C_{\rm init}+\epsilon D_2(n)$,
we have
\[
 \begin{split}
 |a_{j,k}|^2 &\ge
       \frac{c\log(1/\eta)}{\sqrt{\eta R_{j,k}}},\\
 |g_{j,k}| &\le C\sqrt{\eta}\ f_{j,k}.                         \tag{1}
 \end{split}
\]
The initial constant can depend on the trajectory and
step, independently of the horizon. The same remaining
pairs must pass the geometric tests of §4. In particular
at $L=4$ these exclude another 126 ordered pairs of mixed
masks beyond the earlier affine constraints.

The second inequality of (1) is much smaller than the
scale given just by summing the imbalance identity. It
controls the tested row's derivative where that row
accounts for substantial squared hidden movement. The
derivative on the other row at that same time may be
larger.

## 1. Two nearby states on the residual clock

Use the [enlarged block costs](FIXED-MASK-CONES.md#2-a-point-with-small-strong-residual-and-small-partner-derivative),
including the sum of both squared readout derivatives
$g_h^2$ in each block. The estimates and the choice of
a typical time $t$ there apply with the prescribed exception
allowance. Use the same orientation and notation
\[
 A=I_j,\quad B=I_l,\quad E=B\setminus A,\quad
 s=\operatorname{sgn}(a_{j,k}),\quad \sigma_i=s y_i,\quad
 W=\{i\in A:\sigma_i=-1\},\qquad D=\{i\in E:\sigma_i=1\}.
\]
Thus $W\subseteq B$ and $E\ne\varnothing$. Define
\[
 \begin{gathered}
    a=|a_{j,k}|,\quad r=R_{j,k},\quad f=ar,\quad d=\eta r,\\
    a_{j,t}=su,\quad a_{l,t}=-sv,\quad a_{l,k}=-sw ,
                    \qquad u,v>0 .
 \end{gathered}
\]
The value $w$ may be signed. The following bounds use
constants independent of the small step and of $r$:
\[
 \begin{gathered}
 |u-a|+|w|\le C\sqrt d\,a,\quad v\le C\eta f,\quad
 R_{j,t}\le C d,\qquad
 \max_{h,i}|z_{hi,t}-z_{hi,k}|\le C\eta f,\\
 \|g_k\|\le C f,\qquad \|g_t\|\le C\sqrt\eta f,\qquad
 m_{i,t}\ge\log(c/d)\quad(i\in A).                            \tag{2}
 \end{gathered}
\]
In particular the first gradient bound follows directly
from the enlarged cost. The second uses the typical-time
estimate and clock mesh at most one. Constants denoted
$c,C$ may change between displays.

## 2. A change of residual imposes a large readout

By logistic monotonicity and (2),
\[
 0\le\sum_i(\beta_{i,k}-\beta_{i,t})(m_{i,t}-m_{i,k})
                               \le C\sqrt d\,r a^2 .            \tag{3}
\]
Every summand on the left is nonnegative. To obtain the
upper bound expand the four products. In the mixed terms
replace the gate heights by those at the time of their
residual. This leaves
$(a_t-a_k)\cdot(g_k-g_t)$, where $a_t,a_k$ in that
product denote the readout vectors. The product is at
most $C\sqrt d\,r a^2$. The height replacements cost
at most
\[
   C\eta f\left(a(R_{j,k}+R_{j,t})+
            (|w|+v)(R_{l,k}+R_{l,t})\right)
          \le C\eta f a(r+\sqrt d)\le C'\sqrt d\,r a^2.
\]
Here the fixed masks ensure that permanently inactive
inputs have zero height change. This estimate does not
assume bounded logits or hidden vectors.

Choose an input in $A$ with $\beta_{i,k}\ge r/|A|$.
Its new residual is at most $Cd$, and its margin
increases by at least $\log(c'/\eta)$ from $k$ to $t$
as an algebraic difference, regardless of their order
in time. Indeed $m_{i,k}\le\log(C/r)$ and (2) applies.
Its term in (3) proves the first inequality in (1).

We record two consequences. On $A$,
\[
 \begin{split}
 \sum_{i\in A}\beta_{i,k}|m_{i,t}-m_{i,k}|
                                  &\le C\sqrt d\,r a^2,\\
 \sum_{i\in A}(\beta_{i,k}+\beta_{i,t})m_{i,t}
                                  &\le C\sqrt\eta\,r a^2 .     \tag{4}
 \end{split}
\]
For the first, terms with residual ratio outside
$[1/2,2]$ cost at most twice (3). The rest have both
margins positive for small step, so margin differences
are at most $\log 3$. Their total cost $O(d)$ fits
by the first part of (1). For the second use the first
line and
\[
    \sum_{i\in A}\beta_{i,k}[m_{i,k}]_+
                  \le r\log(C/r),
       \qquad \sum_{i\in A}\beta_{i,t}m_{i,t}
                  \le C d\log(C/d)
\]
by $[m_i]_+\le\log(1/\beta_i)$ and concavity of
$x\log(1/x)$. These fit the bound since
$\sqrt\eta\,a^2\ge c\log(1/\eta)/\sqrt r$ and
$\sqrt r\log(1/r)$ is bounded.

## 3. Net pressure on the exclusive inputs

Write $U_i=u z_{ji,t}$ and $V_i=v z_{li,t}$ for the
**rectified** magnitudes in this section. Thus
$m_{i,t}=\sigma_i(U_i-V_i)$ on $A$.
We will show
\[
       \left|\sum_{i\in A}\sigma_i\beta_{i,k} U_i\right|
                                  \le C\sqrt\eta\,r a^2.       \tag{5}
\]
By (2), replacing the gates by their values at $k$
here costs $O(u\eta f r)$, so (5) implies the second
part of (1).

The same estimate with weight $\beta_{i,t}$ follows
immediately from $|g_{j,t}|\le C\sqrt\eta f$.
By (4) it also holds with $V_i$ and weight
$\beta_{i,t}$. Since $v |g_{l,t}|\le C\eta f^2$,
subtraction gives
\[
      \left|\sum_{i\in E}\sigma_i\beta_{i,t} V_i\right|
                                   \le C\sqrt\eta\,r a^2 .      \tag{6}
\]
Here no bound on the unsigned exclusive sum is needed.

Set $P=\sum_{i\in A}\beta_{i,k} V_i$. If
$P\le K\sqrt\eta\,r a^2$ for a sufficiently large
fixed $K$, (5) follows from (4). Otherwise compare
the two readouts on the actual states. For $i\in A$,
\[
 \sigma_i m_{i,k}=(a/u) U_i-(w/v)V_i+O(\eta f a).
\]
Consequently
\[
 |w/v-a/u| P
   \le \sum_{i\in A}\beta_{i,k}
       \big(|m_{i,t}-m_{i,k}|+|1-a/u|m_{i,t}+C\eta f a\big)
   \le C\sqrt d\,r a^2
\]
by (2) and (4). Take $K$ large first, then the step
small. We obtain
\[
                   |w/v-1|\le (C/K)\sqrt r+C\sqrt d
                              \le 1/2.                       \tag{7}
\]

This allows the weights in (6) to be transported to $k$.
On each $i\in E$ the margin at $k$ is
$-\sigma_i (w/v) V_i$ up to an additive error $O(v\eta f)$.
More precisely the weight times $V_i$ obeys
\[
       V_i|\beta_{i,k}-\beta_{i,t}|
                    \le C\left(|w/v-1|+v\eta f\right).
\]
For the multiplicative change use (7) and boundedness
of $x^2\exp(-x/2)$ for $x\ge0$. For the gate change
put $V'_i=v z_{li,k}$, so $|V'_i-V_i|\le C v\eta f$.
If this difference exceeds $V_i/2$, use the bound one
on the residual difference. Otherwise the interpolated
logistic derivative is at most $\exp(-V_i/4)$ and
$x\exp(-x/4)$ is bounded. In particular no small
**absolute** change in a large logit is being assumed.

By (1)'s first bound, $\sqrt r\le C\sqrt\eta\,r a^2$
for small step, and $v\eta f\le C\eta^2 f^2$.
Thus (6) holds with weight $\beta_{i,k}$ as well.
On the full partner mask
$\left|\sum_{i\in B}\sigma_i\beta_{i,k} V_i\right|
\le v|g_{l,k}|+C v\eta f\le C\eta f^2$.
Subtract the exclusive contribution and use (4) again
to obtain (5). This completes the derivative estimate.

## 4. Additional tests on the masks

Use the [strict conditions and cone](FIXED-MASK-CONES.md#1-the-tests)
there, with $A,B,s,W,D,E$ as above. For this section
write $U,V$ for the **signed affine functions** of
that cone, and $M_i=\sigma_i(U_i-[V_i]_+)$ for $i\in A$.
This is linear on the cone, since the partner mask is
fixed. Keep the earlier strict tests. When $D$ is empty
choose an $e\in E$ obeying the earlier conditions (3)–(4).
The extra tests below must hold for that same $e$,
allowing a choice among all possibilities.

Restrict the weak cone by requiring $V_i=0$ on $D$
if it is nonempty, and by requiring $V_e=0$ otherwise.
On this restricted cone at least one of the following
alternatives is necessary.

* **Vanishing height.** A witness has
  $\max_{i\in W} U_i>0$ and, at some $i\in A$,
  $U_i=[V_i]_+=0$.
* **Opposite contacts.** There are $b\in W$ and
  $c\in A\cap B$ of label $s$ with the following two
  witnesses. The first has $M_b=0$ and $U_b>0$.
  The second has $M_b=M_c=0$ and $U_c>0$.
  Only the second witness must realize both equalities.

The witness conditions are necessary in the same
exception sense as (1). To prove this, take a hypothetical
sequence of remaining pairs with $\eta\to0$ failing the
tests. Pass to fixed masks, signs and, when needed, a fixed
exclusive minimizer $e$ as in the earlier proof. Use the
actual two affine functions at $t$, multiplied by the
respective magnitudes $u,v$. Put $H=\max_{i\in W}U_i$.
We have $H\ge c a^2$ by the [sign-run bound](RECIPROCAL-HEIGHTS.md#1-every-remaining-part-of-a-sign-run)
at $k$ and (2). All evaluations required to vanish on
the restricted cone are $o(H)$ on this sequence.
For nonempty $D$ use [the exclusive bound (9)](FIXED-MASK-CONES.md#3-a-vanishing-exclusive-height-relative-to-the-shared-heights)
and $H\to\infty$. Otherwise $V_e<\min_{i\in A} M_i$
by the strict comparison there, and this minimum is
$o(H)$ by (4) since the weights $\beta_{i,k}$ on $A$
sum to $r$.

We use the following consequence of the finite ray
argument in that proof. If certain nonnegative linear
forms on the weak cone have sum negligible relative
to a positive linear form $F$ along a sequence, then
the cone has a witness with all these forms zero and
$F>0$. Otherwise their sum bounds a fixed positive
multiple of $F$ on each generating ray and hence
throughout the cone. We only use this for $F=U_i$ with
$i\in A$. In particular boundedness of all the affine
coefficients relative to $H$ is unnecessary.

If $\sum_{i\in A}\beta_{i,k} U_i=o(rH)$ on a subsequence,
choose an input with $\beta_{i,k}\ge r/|A|$. Then
$U_i=o(H)$, $M_i=o(H)$ by (4), so $[V_i]_+=o(H)$
as well. Fix the input and a maximizer of $H$ by
subselection. Apply the ray argument with the
maximizer's evaluation for $F$. This gives vanishing
height, including when the chosen input is outside $B$.

Otherwise take a subsequence on which that weighted
sum is at least a fixed multiple of $rH$. Its signed
version is $o(rH)$ by (5). Thus there are fixed inputs
$b,c$ in $A$ with opposite labels, $b\in W$ and $y_c=s$,
for which $\beta_{i,k} U_i$ is at least a fixed multiple
of $rH$ for each of the two. Consequently both $U_i$
are at least a fixed multiple of $H$. Also $M_i=o(U_i)$
by (4), so both are shared since otherwise $M_i=U_i$
at the correct input. We have $U_b\le H$ and thus
$M_b=o(H)$. The ray argument with $F=U_b$ gives
the first contact, and with $F=U_c$ it gives both
contacts simultaneously, since $M_b=o(U_c)$.
This proves the necessity assertion by finiteness.
The second normalization allows $U_c/H$ to diverge.

## 5. Consequences and exact checks

The estimates also force small overlap between the
readout derivatives and the hidden movement of the
**same** row. For any fixed $\lambda>0$, at sufficiently
small step
\[
        \sum_{k<n,h} f_{h,k}|g_{h,k}|
                             \le C_{\rm init}+\lambda D_2(n).
\]
Indeed on the exceptional set apply Cauchy–Schwarz
and $\sum_{k,h}g_{h,k}^2\le C_{\rm init}+(2L+1)^2D_2(n)$.
Choose $\epsilon$ small enough, then use (1) on the
rest. This gives no such small factor for the unweighted
sum of squares of readout derivatives.

If both mask orderings with either tested sign fail
the combined necessary conditions, the convergence
and null-basin conclusions of the
[original cone test](FIXED-MASK-CONES.md#1-the-tests)
follow by taking $\epsilon=1/2$.

Run [the replay](verify_o8_fixed_mask_contacts.py)
with `python -B verify_o8_fixed_mask_contacts.py`.
It uses the same 99,903 candidate lines at $L=4$ as in
[the affine enumeration](FIXED-MASK-CONES.md#4-exact-enumeration-for-length-four).
Every extra equality is a face condition on an already
nonnegative evaluation or margin. The two contacts
are tested separately for a common $b,c$ and the same
exclusive minimizer when one is required.

| Tests passed at length four | Ordered test triples | Ordered pairs with some direction |
|---|---:|---:|
| Earlier tests | 4,830 | 7,228 |
| Only vanishing height among the two alternatives | 2,364 | 3,206 |
| Only opposite contacts among them | 594 | 1,048 |
| Both alternatives available | 1,809 | 2,848 |
| At least one available | 4,767 | 7,102 |

In the mask-pair column the alternatives may be realized
in different directions. For example, using the original
hexadecimal grid order, $(\mathtt{81},\mathtt{2481})$
passes the earlier tests but fails the new ones in every
direction. The replay also checks the scalar derivative
bound and (3) on numerical fixed-mask portions, totaling
6,422 checks and 28,409 comparable-residual comparisons.
These finite tests do not establish the limiting claims
by simulation. The remaining mask pairs have not been
proved to occur on divergent trajectories or excluded
by this argument.
