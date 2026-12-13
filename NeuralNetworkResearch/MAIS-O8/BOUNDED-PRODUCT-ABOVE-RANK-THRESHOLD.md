# O8 — bounded logits control the readout above a fixed rank threshold

Use the original simultaneous update at width two, positive
diversity and \(L\ge4\). Fix any \(\eta>0\). Work on an
infinite tail on which **both rows stay live** and
\(\|f_t\|\le C\) at every vertex. Here \(C\ge1\) is fixed
and \(f_t\) is the vector of training logits before multiplication
by their labels. Write
\[
 \begin{gathered}
 Z_{ij,t}=[u_{j,t}\cdot x_i]_+,\qquad f_t=Z_t a_t,\qquad
 P_t=\max_{i,j} Z_{ij,t},\\
 s_t=s_2(Z_t)=\inf_{\|b\|=1}\|Z_t b\|,\qquad
 A_t=\|a_t\|,\qquad D_t=\|a_{t+1}-a_t\| .
 \end{gathered}
\]
The threshold below is on the smaller singular value of
the actual matrix, without normalizing by \(P_t\).

**Theorem.** There are finite constants \(K_*,M_*\),
depending only on the data, \(C\) and the fixed step,
such that at every vertex of this tail
\[
                    s_t\ge K_*\quad\Longrightarrow\quad
                              P_t A_t\le M_* .                \tag{1}
\]
This is deterministic. There is no bound assumed on hidden
norms, inactive depths, sign changes or the number of masks
visited. In particular the conclusion applies on paths with
\(P_t\to\infty\), although that divergence is unnecessary.
The proof uses the infinite future with its logit bound.

The key comparison is with the best improvement available
on a single large column within a fixed readout interval.
When \(P A\) is large, the square root of the additional
improvement controls the cumulative relative movement of
the smaller singular value.

## 1. Local estimates and a pointwise readout bound

Use the notation and estimates of
[the energy near rank deficiency proof](ENERGY-NEAR-RANK-DEFICIENCY.md).
Set
\[
 G(f)=\log 2-\sum_i\omega_i\log(1+\exp(-y_i f_i)),\qquad
 G_t=G(f_t),\qquad g_t=Z_t^\top\nabla G(f_t).
\]
In particular \(D_t=\eta\|g_t\|\). Use Euclidean vector
norms and the Frobenius matrix norm unless otherwise indicated.
For some fixed \(H>0\),
\[
 \begin{split}
 s_t A_t&\le C,\\
 |s_{t+1}-s_t|,\ |P_{t+1}-P_t|
       &\le\|Z_{t+1}-Z_t\|\le H A_t .                       \tag{2}
 \end{split}
\]
The last bound follows from the hidden update, the Lipschitz
rectifier and the finite grid. For the first difference use
the singular-value Lipschitz bound in operator norm.

We recall two inputs from the cited proof. By its
[logit difference estimate](ENERGY-NEAR-RANK-DEFICIENCY.md#1-a-logit-difference-estimate),
for some \(C_1\ge1\) whenever \(A_t,A_{t+1}\le1\),
\[
 s_t^2 D_t^2\le\|Z_t(a_{t+1}-a_t)\|^2
            \le C_1(A_t^2+D_t^2+D_{t+1}^2).                 \tag{3}
\]
The estimate uses strong concavity on the bounded logit
range and includes the product error from the simultaneous
update. By its
[fixed block estimate](ENERGY-NEAR-RANK-DEFICIENCY.md#2-a-gain-estimate-allowing-exceptional-amplitudes)
there are fixed \(N\ge2,\ c>0,\ C_2<\infty\) and \(K_1\)
such that whenever \(e=n+N\) and \(s_t\ge K_1\) on
\([n,e)\),
\[
       G_e-G_n\ge c\sum_{t=n}^{e-1} A_t^2
                          - C_2\sum_{t=n}^{e}D_t^2 .         \tag{4}
\]
Here the exceptional readout cost in that estimate is
zero at every pre-step. In particular \(N,c,C_2\) are
fixed before we increase the rank threshold. The liveness
hypothesis is the one used for the separator bound in
the block proof. Both inputs allow arbitrary changes in
the masks.

**Pointwise claim.** For \(s_t\) sufficiently large,
\[
                         D_t\le C_3 A_t/s_t                 \tag{5}
\]
with \(C_3=2\sqrt{C_1}\). Indeed, for \(s_t\ge K_2\)
large enough, (2) gives \(s_{t+1}\ge s_t/2\) and
\(A_t,A_{t+1}\le1\). If (5) fails and \(K_2^2\ge4C_1\),
(3) gives
\[
      D_{t+1}\ge s_t D_t/\sqrt{2C_1},\qquad
      A_{t+1}\le A_t+D_t\le (s_t/C_3+1)D_t .
\]
By increasing \(K_2\) these imply \(D_{t+1}\ge2D_t\)
and \(s_{t+1}D_{t+1}>C_3 A_{t+1}\). Thus failure
propagates forward until the singular value falls
below the range of this implication.

Suppose failure starts at \(p\) with \(r=s_p\ge2K_2\).
Stop at the first \(q>p\) with \(s_q<r/2\). Such a
stop must exist, since otherwise \(D_t\) doubles forever
from a positive value while \(A_t\le2C/r\).
At the stop \(s_q\ge r/4\) by the preceding step.
We have \(D_{q-1}\le6C/r\) and
\(\sum_{t=p}^{q-1}D_t\le2D_{q-1}\).
For \(p<t<q\) the preceding two displayed inequalities
give \(A_t\le C_4D_t\) with \(C_4\) independent of \(r\).
Also \(A_p\le C/r\). The total change in \(s\) is
therefore at most \(C_5/r\) by (2), impossible for
large \(r\). This proves (5) above a fixed threshold.

## 2. Uniform gain on complete blocks

Choose \(K\ge K_1\) sufficiently large for (5).
Whenever \(s_t\ge K\), (2) and (5) give
\[
     (1-C_3/K)A_t\le A_{t+1}\le(1+C_3/K)A_t,\qquad
               |s_{t+1}-s_t|\le (HC/K^2)s_t .               \tag{6}
\]
Increase \(K\) so that on a block of \(N\) steps
starting with \(s_n\ge2K\), the two quantities stay
between one half and twice their starting values,
including the endpoint. This follows by induction
using the bounds in (6) for at most \(N\) steps.
The same factor of two applies between any two vertices
of the block by the corresponding products, taking
\((1-C_3/K)^N,(1-HC/K^2)^N\ge1/2\) and the analogous
upper products at most two.

In particular the entire block has \(s_t\ge K\),
and the last \(D_e^2\) in (4) is bounded by
\(4C_3^2 A_{e-1}^2/K^2\) by (5) at \(e\). Applying
(5) at all other terms as well and choosing
\(5 C_2 C_3^2/K^2\le c/2\) gives
\[
                  G_e-G_n\ge (c/2)\sum_{t=n}^{e-1}A_t^2 .
                                                               \tag{7}
\]
No convergence of \(G_t\) between different blocks
has been used.

## 3. Comparing with a single column

Start at a vertex \(p\) and put \(S=P_p>0\). Choose
the column attaining \(S\), relabeling it column one
throughout the comparison. Write \(z_t\) for that
column and \(y_t^{\rm col}\) for column two. Consider
vertices satisfying
\[
       \|Z_t-Z_p\|\le S/4,\qquad s_t\ge K,\qquad
                          A_t\ge M/S,                        \tag{8}
\]
where \(M\) will be a fixed large constant. Then
\(\|z_t\|\ge3S/4\) and \(\|Z_t\|\le C_6 S\) by the
finite number of entries. Fix \(D=2C\) and define
\[
      V_t=\max_{|\alpha|\le D/S}G(\alpha z_t),\qquad
                        F_t=G_t-V_t .
\]
The scalar constraint is held fixed for this start
and all later vertices being compared. The zero
competitor gives \(V_t\ge0\), so \(F_t\le\log2\).
Also \(\|\nabla G\|\le1\), and therefore at any
two vertices
\[
              |V_t-V_u|\le(D/S)\|Z_t-Z_u\| .                 \tag{9}
\]

We claim there are \(c_7,C_7>0\) such that on (8)
\[
                      c_7 s_t^2 A_t^2\le F_t
                                 \le C_7 s_t^2 A_t^2.         \tag{10}
\]
These constants can be chosen independently of \(M\ge2D\)
and of any further increases of \(K\). For \(|\alpha|\le D/S\)
write \(d=a_t-\alpha e_1\), where \(e_1\) is the first
readout coordinate vector. Then
\(A_t/2\le\|d\|\le3A_t/2\). The logits of every such
competitor are bounded by \(D C_6\) in norm. Taylor
expansion at the actual \(f_t\) gives
\[
 c_8\|Z_t d\|^2
 \le G_t-G(\alpha z_t)-g_t\cdot d
 \le C_8\|Z_t d\|^2                                         \tag{11}
\]
for fixed \(c_8,C_8>0\), since all logistic curvatures
on this compact range are strictly positive. The linear
term is at most \(3 C_3 A_t^2/(2\eta s_t)\) in absolute
value by (5). As \(\|Z_t d\|\ge s_t A_t/2\), choosing
\(K\) sufficiently large makes the linear error at most
\(c_8 s_t^2 A_t^2/8\). Taking the best competitor
yields the lower bound in (10).

For the upper bound take specifically
\(\alpha=\langle z_t,f_t\rangle/\|z_t\|^2\), feasible
as \(|\alpha|\le4C/(3S)\). Its residual norm is
\[
 \begin{aligned}
 \|Z_t d\|
  &= |a_{2,t}|\operatorname{dist}(y_t^{\rm col},
                                      \operatorname{span}(z_t))\\
  &= |a_{2,t}|\frac{s_1(Z_t)s_t}{\|z_t\|}
                                      \le C_9 A_t s_t .
 \end{aligned}
\]
The second equality follows by taking the determinant
of the two-column Gram matrix. This is where width two
is used. Applying (11) at this competitor proves the
upper bound in (10). The compact scalar comparison avoids
any need to control a maximizer on the full line.

## 4. Cost of changing the singular value

Suppose an entire block \([n,e]\) of \(N\) steps obeys
(8) and starts with \(s_n\ge2K\). The loss in the
comparison (9) is at most
\[
              \frac{D H}{S}\sum_{t=n}^{e-1} A_t
                    \le\frac{D H}{M}\sum_{t=n}^{e-1} A_t^2 .
\]
Choose \(M\ge2D\) so large that \(D H/M\le c/4\).
Equations (7) and (9) now imply
\[
                 F_e-F_n\ge(c/4)\sum_{t=n}^{e-1} A_t^2 .
\]
Both values are positive by (10). For each pre-step
\(t\) of this block, by (6) and (10),
\(\sqrt{F_e}+\sqrt{F_n}\le8\sqrt{C_7}s_t A_t\).
Expand the numerator as a sum over pre-steps before
dividing by this common denominator. This yields
\[
             \sqrt{F_e}-\sqrt{F_n}
                      \ge c_{10}\sum_{t=n}^{e-1} A_t/s_t ,
         \qquad c_{10}=c/(32\sqrt{C_7}).                     \tag{12}
\]
Consequently on any consecutive collection of such
blocks using the same starting comparison,
\[
       \sum_t A_t/s_t\le C_{10},\qquad
       \sum_t|\log s_{t+1}-\log s_t|\le 2H C_{10},
       \qquad C_{10}=\sqrt{\log 2}/c_{10}.                   \tag{13}
\]
The logarithm bound uses (2) and the one-step ratio
bound in (6). These constants are independent of
the number of blocks, their starting scale and any
stopping factor used below.

## 5. Excluding a large product at the start

Fix \(K,M,N\) and the constants of (10)–(13) as above.
Choose \(L_0>\max(2,\exp(2H C_{10}))\) and set
\(K_*=2L_0 K\). If (1) fails for every finite \(M_*\),
we may choose starting vertices, even on different
trajectories with these same bounds, such that
\[
        r=s_p\ge K_*,\qquad S=P_p,\qquad S A_p\to\infty .
\]
By \(r A_p\le C\) this forces \(S\to\infty\) and
\(r/S\to0\). For a late such start use the grid of
vertices \(p+iN\). Stop at its first vertex \(q>p\)
satisfying at least one of
\[
 \|Z_q-Z_p\|\ge S/8,\qquad
 s_q\notin(r/L_0,L_0r),\qquad A_q\le 2M/S.                    \tag{14}
\]
The start itself satisfies none of these tests. At each
grid vertex before the stop we have \(s>2K\) and
\(A>2M/S\). By (6) the next whole block, including
its endpoint, has \(s\ge K\) and \(A\ge M/S\).
By (2) its matrix displacement from that grid vertex
is at most \(N H C/K\), which is less than \(S/8\)
for all sufficiently late members of the sequence.
Thus every such block, including the block entering
the stop, satisfies (8). If no stop existed, every
block would increase \(F\) by at least \(c N M^2/(4S^2)>0\)
at this fixed start, contrary to \(F\le\log 2\).

Apply (13) through the stopping vertex. It implies
\(r/L_0<s_t<L_0r\) throughout, excluding the singular
value test. The total matrix displacement is at most
\[
    H\sum_{p\le t<q} A_t
          \le H L_0 r C_{10}=o(S),
\]
excluding the first test. Finally \(F_q\ge F_p\), so
by (10),
\[
             A_q\ge \sqrt{c_7/C_7}\,(r/s_q)A_p
                       \ge \sqrt{c_7/C_7}\, A_p/L_0 .
\]
This exceeds \(2M/S\) for sufficiently large \(S A_p\).
No test in (14) can hold, a contradiction. This proves
the uniform bound (1).

In particular, along any bounded-logit trajectory with
both rows live, every sequence with \(P_t A_t\to\infty\)
eventually lies below the same absolute singular-value
threshold. The estimate does not bound the duration or
the motion of such nearly dependent columns. It leaves
open their repeated connections to the full-rank
passages of [the loss oscillation theorem](LOSS-OSCILLATION-ON-ESCAPE.md).
