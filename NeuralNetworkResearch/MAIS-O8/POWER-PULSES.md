# O8 — power lower bounds for concentrated residuals

Use [the clock excursions](CLOCK-EXCURSIONS.md) with
$L\ge4$, positive diversity and two infinitely reversing
survivors with no finite-time readout zeros. Reset on a
tail with fixed **nonnested** training masks $I_1,I_2$.
Thus both differences of the two sets are nonempty.
Use the simultaneous iteration, with
\[
 \begin{gathered}
 z_{hi}=[u_h\cdot x_i]_+,\qquad Z_h=\max_i z_{hi},
 \qquad m_i=y_i\sum_h a_h z_{hi},\qquad
 \beta_i=\omega_i/(1+\exp m_i),\\
 R_h=\sum_{i\in I_h}\beta_i,\qquad
 g_h=\sum_i y_i\beta_i z_{hi},\qquad
 H_h=\sum_{i\in I_h}y_i\beta_i x_i,\qquad
 d=(g,(a_h H_h)_h),\\
 \theta=(a,u),\quad \Delta\theta=\eta d,\quad
 f_h=|a_h|R_h,\qquad D_2(T)=\sum_{k<T,h} f_{h,k}^2 .
 \end{gathered}
\]
The symbol $a$ also denotes a single tested amplitude
when the index and time have been specified. Use
$B=2L+1$, $\omega_*=\min_i\omega_i>0$ and the separator
$(0,-1,1)$, so $R_h/\sqrt2\le\|H_h\|\le B R_h$.

**Theorem.** For any $\epsilon>0$ and $\delta_0>0$ there
are constants $c>0$ and a positive upper step bound,
depending on the data and those choices, such that at any
sufficiently small fixed step and every finite horizon
$[0,T)$ the following holds. Except for pairs $(j,k)$
of total weight at most $C_{\rm init}+\epsilon D_2(T)$,
using weight $f_{j,k}^2$, write $a=|a_{j,k}|$,
$r=R_{j,k}$, $f=ar$, $l=3-j$. Then
\[
                         \eta a^2 r\ge c\eta^{-1/6}.           \tag{1}
\]
One may
take the windows $\mathcal I$ and the typical reference
time $t$ of [the clock proof](CLOCK-EXCURSIONS.md#4-uniform-suppression-of-the-readout-derivative)
on these same pairs. If for some $m\in\mathcal I$
\[
        \sum_{i\in I_j}\beta_{i,m}|a_{j,t}|z_{ji,t}
                                        \ge\delta_0 r a^2,     \tag{2}
\]
then in fact
\[
                         \eta a^2 r\ge c\eta^{-2/3}.           \tag{3}
\]
The initial constant may depend on the trajectory and
fixed step, independently of $T$. The reference time
is one of the times with $R_{j,t}/p_t\le C\eta r$
in the cited proof, where $p$ denotes its clock speed.

The proof uses the fact that squared changes of the
hidden velocity, up to a residual threshold, are paid
by a signed gradient difference. This makes it hard
to get from a small earlier residual to the tested one.
The cost that remains in this estimate comes in part
from the **other** row's readout derivative on the
whole approach to the tested state. We first give a
quantitative bound for it.

## 1. A quantitative projected-imbalance estimate

We may assume the two mask differences are not each
of a single label opposite to the other difference.
That case has bounded $D_2$ by
[the empty cancellation event](FULL-HEIGHT-AT-REVERSAL.md#1-orientations-that-need-analysis),
so an initial constant suffices. In the remaining
nonnested cases **every** pre-step has an active
negative margin. Indeed both masks contain both labels
since the two readouts reverse infinitely often.
Equal signs give a mistake. Opposite signs would need
each mask difference to have the sign of its own row
at every point to avoid a mistake. Thus, writing
$R$ for the active-union residual, we have
\[
              1\ge p\ge R\ge\omega_*/2 .                      \tag{4}
\]

Use $\Pi_h$ for orthogonal projection on the span
of the inputs in $I_h$. After a further finite initial
prefix,
\[
    J_h=\|\Pi_h u_h\|^2-a_h^2\ge0,\qquad
        |a_h|\le\|\Pi_hu_h\|,\qquad
              Z_h/B\le\|\Pi_hu_h\|\le C Z_h .
\]
These are the [projected bounds](FULL-HEIGHT-AT-REVERSAL.md#5-joint-concentration-for-both-kinds-of-movement)
after each row has reversed at least once. We may
reset here and absorb all earlier weights and jumps
in the initial constant. With $J=(J_1,J_2)$ and
$\pi_h=(J_h+J_h')/(\|J\|+\|J'\|)$, taken zero for
zero denominator, we have $0\le\pi_h\le1$ and
\[
       \|J'\|-\|J\|=
        \eta^2\sum_h\pi_h(\|a_h H_h\|^2-g_h^2).
\]
We prove, for $\lambda=\eta^{1/3}$,
\[
        \sum_{k<T,h}\pi_{h,k}(f_{h,k}^2+g_{h,k}^2)
                       \le C_{\rm init}+C\lambda D_2(T).      \tag{5}
\]
By the displayed telescope it suffices to bound the
$f_h^2$ terms. We give the dependence on $\eta$
directly, without varying a fixed-exception estimate
whose constants have not been priced.

### 1.1. Bin estimates

Use the partition into residual-time bins $U$ of
[the reciprocal-height estimate](RECIPROCAL-HEIGHTS.md#2-a-residual-time-partition).
Their $p$ masses are comparable to $1/\eta$. With
$\Lambda_h=\sum_{m\in U}R_{h,m}$ and
\[
 B_U=\sum_h\Lambda_h\sum_{m\in U} a_{h,m}^2R_{h,m}
       +\sum_{m,n\in U}p_mp_n\|\theta_m-\theta_n\|^2 ,
\]
we have
\[
 \sum_U B_U\le C_{\rm init}+C D_2(T),\qquad
 \max_{m,n\in U,h,i}|z_{hi,m}-z_{hi,n}|
                                      \le C\eta\sqrt{B_U}.
                                                               \tag{6}
\]
The case of insufficient total duration is absorbed in
the initial constant as there. In each row and bin
discard pairs with $r<\lambda\Lambda_j$. Their weight
is at most $\lambda B_U$. Of the at most $1/\lambda$
remaining pairs per row discard those with
$f^2<\lambda^2 B_U$, at the same cost. Hence
\[
       \Lambda_j\le r/\lambda,\qquad
       \sqrt{B_U}\le f/\lambda,\qquad
       \Lambda_l\ge c_1/\eta .
\]
The last bound uses (4) and $1/\lambda=o(1/\eta)$.

For a remaining pair there is a time $t_0\in U$
with
\[
 \begin{split}
       R_{j,t_0}&\le C\eta\Lambda_j,\qquad
       \|\theta_{t_0}-\theta_k\|\le C\sqrt{\eta B_U/r},\\
       |a_{l,t_0}|&\le C\eta\sqrt{B_U}.                       \tag{7}
 \end{split}
\]
Indeed choose a time with probability proportional to
$p_m$. The mean of $R_{j,m}$ is at most $C\eta\Lambda_j$.
The mean squared displacement from $k$ is at most
$C\eta B_U/r$ by $p_k\ge r$. On the first event
$R_l$ is bounded below by (4) at small step, so the
mean of $|a_l|^2$ restricted by its indicator is at
most $C\eta B_U/\Lambda_l\le C\eta^2 B_U$. Apply
Markov's inequality with suitable fixed factors.

The displacement bound in (7) is $o(a)$ uniformly since
$\sqrt{\eta r}/\lambda\le\eta^{1/6}$. The tested row has
its tested sign $s$ at $t_0$ and magnitude at least $a/2$.
Every input in $I_j$ has positive margin there since
$R_{j,t_0}\le C\eta/\lambda$. Thus all its wrong inputs
for sign $s$ are shared and the partner has sign $-s$.
Write $H$ for the largest such wrong activation at
$k$, $P=Z_{j,k}$, $Q=Z_{l,k}$. We have $H\ge c_2 a$
by [the sign-run estimate](RECIPROCAL-HEIGHTS.md#1-every-remaining-part-of-a-sign-run).
The height changes in (6) are $o(H)$ and hence
\[
 Q\ge \frac{c_3 a H}{\eta\sqrt{B_U}}
                  \ge \frac{c_3\lambda H}{\eta r},\qquad
                        |a_{l,k}|\le C\eta^{1/6}a.             \tag{8}
\]
Indeed the partner's contribution on the maximizing
wrong input at $t_0$ has to exceed $aH/4$, and the
resulting lower bound for its activation absorbs
the height change. In particular $J_{l,k}\ge Q^2/(2B^2)$.

### 1.2. The sign runs and the weighted sum

Put $K_1=\eta^{-1/6}$, so $K_1^{-2}=\lambda$ and
$K_1/\sqrt\eta=\lambda/\eta$. Choose a fixed
$\kappa>0$ small enough that
$Q\ge\kappa K_1 H/\sqrt\eta$ by (8).
Discard pairs with
\[
                         P>\kappa K_1 H/\sqrt\eta .
\]
Their total weight is at most $C_{\rm init}+C\lambda D_2(T)$
by [the bad-run charge](FULL-HEIGHT-AT-REVERSAL.md#3-charging-a-bad-sign-run-once).
Here are the details needed for this growing threshold.

Take the first such pair remaining in each sign run.
Through the next reversal $n$ of that row its gates change
by at most $C H$, and its remaining weight before state
$n$ is at most $C H^2/\eta$. Either the partner spends
at least $Q^2/(4B^2)$ in squared readout jumps by then,
or its activation maximum is still at least $c Q$
by the projected imbalance lower bound at $k$.
In the latter case the [opposite-sign bound](FULL-HEIGHT-AT-REVERSAL.md#2-a-static-observation-at-the-opposite-sign)
gives $\|g_n\|^2\ge c\min(P,Q)^2$.
Its mask hypotheses hold because all tested wrong
inputs are shared and the two exclusive label sets
cannot be single and opposite. The static threshold
is fixed and the new ratio $\kappa K_1/\sqrt\eta$
tends to infinity. Thus for $n<T$ either case costs
at least $c K_1^2 H^2/\eta$ in $\sum\|g\|^2$
on $[k,n]$. These intervals overlap at most twice
per row. Apply
$\sum\|g\|^2\le C_{\rm init}+C D_2(T)$.
For $n\ge T$ the one remaining run per row costs
at most $C H^2/\eta\le C\eta Q^2/\lambda^2$ by (8).
Use [the historical bound](FIXED-MASK-RESIDUAL-TIME.md#3-removing-the-maximum-loss-term-on-reversing-paths)
$Q^2\le C_{\rm init}+C\eta^2 D_2(T)$ to finish this
discard since $\eta^3/\lambda^2\le\lambda$.

On pairs still remaining,
$J_{j,k}+J_{j,k+1}\le C P^2$, so
$\pi_{j,k}\le C P^2/Q^2$. Keep the **first** lower
bound on $Q$ in (8) to obtain
\[
      \pi_{j,k} f^2
       \le C\frac{K_1^2 H^2}{\eta}
              \frac{\eta^2 B_U}{a^2 H^2}\,a^2 r^2
       = C\eta K_1^2 B_U r^2 .
\]
In any row and bin with such a pair the sum of $r^2$
is at most $\Lambda_j\le1/\lambda$.
Since $\eta K_1^2/\lambda=\lambda$, (6) and the
discard bounds prove (5). This summation saves a
factor of $\lambda$ compared to bounding $B_U/f^2$
separately at each retained pair.

### 1.3. Record norms and necessary sign changes

A consequence of (5) is the uniform power estimate
\[
   N_*^2:=\max_{k\le T}\|\theta_k\|^2
                        \le C_{\rm init}+C\eta^{7/3}D_2(T).
\]
Indeed the positive increments of $\|J\|$ sum to at
most $B^2\eta^2\sum_{k,h}\pi_{h,k} f_{h,k}^2$ by the
exact telescope. The unprojected imbalance adds only
a constant perpendicular square per row on fixed masks.
Apply [the post-reversal comparison (22)](TWO-REVERSERS-LARGE-READOUTS.md#5-iteration-and-proof-of-the-theorem).
It follows that
\[
 \left|\sum_{k<T,h}(\|\Delta u_{h,k}\|^2-(\Delta a_{h,k})^2)\right|
     \le C_{\rm init}+C\eta^{1/3}\sum_{k<T,h}\|\Delta u_{h,k}\|^2 .
\]
This follows from the imbalance identity and the separator.

If $D_2$ diverges, consider the first horizons $T_i$
reaching $2^i$. For late $i$ at fixed step the overshoot
at $T_{i-1}$ is at most
$C\eta^{7/3}D_2(T_{i-1})$, since a single increment
is at most the pre-step squared norm. Thus the epoch
$[T_{i-1},T_i)$ carries at least $D_2(T_i)/3$ at small
step. Use (1) with allowance $1/12$, applied through
$T_i$. At least $D_2(T_i)/6$ in that epoch satisfies
the power bound, once the initial constant is absorbed.
On any one row sign run restricted to the epoch, the
signed separator projection gives
$\eta\sum f_{h,k}\le2\sqrt2 N_*$ with $T=T_i$.
Since $f_{h,k}\le N_*$, the run contributes at most
$2\sqrt2 N_*^2/\eta\le C\eta^{4/3}D_2(T_i)$.
Hence **at least $c\eta^{-4/3}$ different row sign runs**
must carry points of (1) on every sufficiently late
doubling. Runs are counted separately by row. This
does not bound the ordinary duration of a doubling.

## 2. Localizing the small partner derivative

Now use the [three-bin construction](CLOCK-EXCURSIONS.md#1-a-segment-on-both-sides-of-the-tested-state)
with **fixed** exception allowances, independent of
the step. Allow a part of $\epsilon$ for that construction
and another part for (1) of the
[full-height estimate](FULL-HEIGHT-AT-REVERSAL.md).
Thus at the tested state $Z_j\le C\sqrt\eta\,r Z_l$.
The chosen intervals $\mathcal I=[b,e)$ contain
at least $c/\eta$ preceding steps before $k$ by
the clock upper bound one, and have at most $C/\eta$
steps by (4). On each such interval the clock theorem
gives
\[
 \sum_{\mathcal I}R_j\le C r,\quad
  \sup_{\mathcal I}\|\theta_m-\theta_k\|\le C\eta f,\quad
  \sup_{\mathcal I}|a_l|\le C\eta f,\quad
  \sup_{\mathcal I}|g_j|\le C\eta f .                          \tag{9}
\]
In particular $a/2\le |a_{j,m}|\le2a$ there.
Since $a\le C Z_{j,k}$, the changes of all heights are
$O(\eta Z_{j,k})$. Thus $Z_{l,m}$ remains comparable
to $Z_{l,k}$ and $|a_{l,m}|=o(Z_{l,k})$.
The projected imbalance formulas give $\pi_{l,m}\ge c$
throughout $\mathcal I$ since $J_{l,m}\ge c Z_{l,k}^2$
and the denominator is at most $C Z_{l,k}^2$ by
the height bounds, also after the last update.

The intervals $\mathcal I$ have bounded multiplicity
over the tested pairs. In the three-bin construction
at most a fixed number of pairs survives in each middle
bin by its fixed residual-fraction threshold. A step
can belong to at most three triples. Consequently by
(5) we can require, except for the remaining part of
the allowed weight,
\[
                      \sum_{\mathcal I}g_l^2\le C\lambda f^2.  \tag{10}
\]
Indeed sum the left sides and discard failures with
a sufficiently large constant on the right. The
resulting trajectory constant may include $1/\lambda$
at the fixed step.

## 3. A bound on how quickly the hidden velocity can grow

On the approach to the tested time $k$ put
\[
   V_n=a_{j,n}H_{j,n},\qquad
   E_n^2=\|g_n\|^2+\|a_{l,n}H_{l,n}\|^2,\qquad r_n=R_{j,n}.
\]
Here $V_n$ is a vector and $\|d_n\|^2=\|V_n\|^2+E_n^2$.
For successive pre-steps of $\mathcal I$ write
\[
  \mathcal D_n=\sum_{i\in I_1\cup I_2}
             (\beta_{i,n}-\beta_{i,n+1})(m_{i,n+1}-m_{i,n})
                  \ge0.
\]
With $\Delta V_n=V_{n+1}-V_n$ we have
\[
 \begin{split}
   \mathcal D_n&\le\eta\,d_n\cdot(d_n-d_{n+1})
                              +C\eta^2\|g_n\|\|d_n\|,\\
   \|\Delta V_n\|^2&\le C a^2(r_n+r_{n+1})\mathcal D_n
                                            +C\eta^2 E_n^2 .  \tag{11}
 \end{split}
\]
For the first inequality expand the bilinear margins
with the initial gradient in the term with $\beta_{i,n}$
and the terminal gradient in the term with $\beta_{i,n+1}$.
The exact remainder is
\[
  \eta^2\sum_i(\beta_{i,n}+\beta_{i,n+1})y_i
            \sum_{h:i\in I_h}g_{h,n}(a_{h,n}H_{h,n})\cdot x_i .
\]
The fixed masks and total weights give the stated bound.
For the second inequality the absolute derivative of
the logistic residual as a function of its margin is
at most the residual. Thus
\[
     |\beta_{i,n+1}-\beta_{i,n}|^2
        \le(\beta_{i,n}+\beta_{i,n+1})
           (\beta_{i,n}-\beta_{i,n+1})(m_{i,n+1}-m_{i,n}).
\]
Use Cauchy–Schwarz on $I_j$ and
$\Delta V_n=a_{j,n}\Delta H_{j,n}+\eta g_{j,n} H_{j,n+1}$.

It follows for a sufficiently small data constant $c_0$
that whenever $\eta a^2(r_n+r_{n+1})\le c_0$,
\[
     \|V_{n+1}\|^2-\|V_n\|^2
                 \le C(E_n^2+E_{n+1}^2+\eta^2\|V_n\|^2).       \tag{12}
\]
Indeed expand $d_n\cdot(d_n-d_{n+1})$ in (11).
Its tested hidden part is
$(\|V_n\|^2-\|V_{n+1}\|^2+\|\Delta V_n\|^2)/2$.
The remaining terms after division by $\eta$ cost
$O(E_n^2+E_{n+1}^2+\eta^2\|V_n\|^2)$ by Young's
inequality. Use the second line of (11) and absorb
the coefficient of $\mathcal D_n/\eta$ by the small
threshold. This proves (12).

## 4. Crossing the residual threshold

Here is the local implication we need. Suppose for a
number $0<\gamma\le1$ tending to zero with the step
there is a state $b'\in[b,k)$ with
\[
       r_{b'}\le C_0\gamma r,\qquad
       \sum_{n=b'}^k E_n^2\le C_0\gamma^2 f^2,\qquad
                                   \eta\le\gamma.             \tag{13}
\]
Then, for a fixed $c_1>0$,
\[
                              \eta a^2 r\ge c_1/\gamma .      \tag{14}
\]
The constants may depend on (9) and $C_0$.

For a large fixed $L_1>C_0$ stop at the first
$n+1\le k$ after $b'$ with $r_{n+1}\ge L_1\gamma r$.
It exists since $r_k=r$ and $L_1\gamma<1$ at small
step. If $\eta a^2r\ge c_0/(2L_1\gamma)$ there is
nothing to prove. Otherwise (12) applies through
state $n$, excluding the crossing update. Its sum
gives
\[
                   \|V_n\|\le C_1\gamma f,\qquad
                   r_n\le C_2\gamma r .
\]
Indeed $\|V_{b'}\|\le2Ba C_0\gamma r$ and
$\sum_{\mathcal I}\|V_m\|^2\le C a^2(\sum_{\mathcal I}r_m)^2
\le C f^2$. Use (13) and the separator
$\|V_n\|\ge a r_n/(2\sqrt2)$. The resulting constants
are independent of $L_1$.

Choose $L_1\ge 4|I_j| C_2$, also increasing it to
exceed $C_0$. On some input in $I_j$ the new residual
is at least $r_{n+1}/|I_j|$ and at least four times
its old value. Its margin therefore fell by at least
$\log 4$, since the logarithm of the logistic residual
is 1-Lipschitz. This proves
$\mathcal D_n\ge c_2 r_{n+1}$ even when the crossing
skips many intermediate scales. On the other hand
$\|d_n\|\le C\gamma f$ by (13), and
$\|d_{n+1}\|\le C a r_{n+1}$ by the crossing
condition, (13) and the bound on the tested readout.
The first inequality of (11) yields
\[
        c_2 r_{n+1}\le \mathcal D_n
                           \le C\eta\,\gamma f a r_{n+1}.
\]
This proves (14) also in the second case.

## 5. The two choices of time interval

For (1) take $\gamma=\sqrt\lambda=\eta^{1/6}$.
The whole preceding part of $\mathcal I$ contains a
state with $r_{b'}\le C\eta r$ by (9) and its length
lower bound. The estimate on $E_n^2$ follows from
(10) for the partner derivative, and (9) gives
$O(\eta^2 f^2)$ per step for the other two terms
over at most $C/\eta$ steps. Thus (13) holds.

For (3) use (2) and the
[two-contact estimate](CLOCK-EXCURSIONS.md#5-when-the-partner-derivative-is-small-too).
This gives $|g_{l,m}|\le C_{\delta_0}\eta f$ for
$m,m+1\in\mathcal I$. It includes $m=k$ by the
two-sided window. Consequently $E_m^2\le C\eta^2f^2$
uniformly through $k$. Choose $\gamma=\eta^{2/3}$.
There are at least $\lceil\eta^{-2/3}\rceil$ steps
immediately before $k$ in the interval at small step.
On those steps (9) gives some $r_{b'}\le C\eta^{2/3}r$.
Summing $E_m^2$ from there through $k$ gives at most
$C\eta^{4/3}f^2$. Apply (14) to complete the proof.

For example, any prescribed upper bound for
$\eta^{1+\alpha}|a_j|^2 R_j$ on the tail, with
$\alpha<1/6$, forces convergence at sufficiently
small step depending on that bound and $\alpha$.
Indeed apply (1) with exception allowance $1/2$
and absorb the tail into the exception, then use the
[finite energy implication](RESIDUAL-PERSISTENCE.md#4-what-a-nonconvergent-reversing-pair-would-require).
A similar assertion with $\alpha<2/3$ requires the
contact hypothesis on enough of the tested weight.
These conclusions neither rule out unbounded growth
at a fixed step nor establish a numerical step threshold.

## 6. Finite checks

Run `python -B verify_o8_power_pulses.py`. At lengths
four through six, 2,618 fixed-mask step pairs passed
the margin expansion and hidden velocity checks. The
3,848 small-step row checks included 245 increases in
hidden velocity norm. A separate scalar check tested
4,199 jumps by a factor of at least four. These tests
cover local algebra, leaving the asymptotic claims
to the proofs above.
