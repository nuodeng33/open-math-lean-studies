# O8 — intersecting hinge and movement conditions on two fixed masks

Use the [fixed-mask hypotheses](FIXED-MASK-RESIDUAL-TIME.md)
at $L\ge4$, positive diversity and sufficiently small fixed
step. Reset on the fixed-mask tail with two surviving rows
whose readouts reverse infinitely often with no finite-time
zeros. Each mask is mixed since otherwise the readout is
monotone. Write $z_{hi}=[u_h\cdot x_i]_+$,
$m_i=y_i\sum_h a_h z_{hi}$, $\beta_i=\omega_i/(1+e^{m_i})$,
$\omega_*=\min_i\omega_i>0$, $R_h=\sum_{i\in I_h}\beta_i$
on the fixed mask $I_h$, and $R$ for the residual on the union.
Use
\[
   A=\|a\|,\quad\mathcal E=\sum_i\omega_i[-m_i]_+,\quad
   d_t=(\theta_{t+1}-\theta_t)/\eta,\quad
   D_2(T)=\sum_{t<T,h} a_{h,t}^2R_{h,t}^2 .
\]

**Result.** Nonconvergence requires **both** the
[contact test](FIXED-MASK-CONTACTS.md#4-additional-tests-on-the-masks)
in some orientation and the following hinge test in some
orientation. These orientations may differ. Order the rows
as $j,l$, choose a sign $s$, and put $P=I_j$, $Q=I_l$,
\[
    W=\{i\in P:y_i=-s\},\qquad D=\{i\in Q\setminus P:y_i=s\}.
\]

1. Require $W\subseteq Q$ and **$D\ne\varnothing$**.
2. For affine evaluations $U_i=U\cdot x_i$, $V_i=V\cdot x_i$
   require strict signs for both masks (positive inside,
   negative outside), and
   $s y_i(U_i-\mathbf1_{i\in Q}V_i)>0$ on $P$.
3. In the weak cone given by relaxing these strict inequalities
   require a witness satisfying
   \[
       V_i=0\quad(i\in D),\qquad \max_{w\in W}U_w>0 .          \tag{1}
   \]

Failure of the combined test forces convergence to a finite
balanced zero-readout endpoint. At length four this excludes
**3,824 additional ordered pairs** beyond the contact test,
leaving 3,278 of 17,689. These counts do not give probabilities.

## 1. Why a second orientation test is needed

The contact proof tests the pairs carrying most of $D_2$.
At those times a correctly classified exclusive set on the
partner can suffice. Apply separately the
[exclusive-height inequality](EXCLUSIVE-HEIGHT-TEST.md)
with fixed $K,T_{\rm cut}\ge1$, $0<\rho<\omega_*/4$
and $\xi>0$. Here $T_{\rm cut}$ is a height cutoff.
Write $\mathcal Y$ for exactly the charged set of that
theorem. Its left side includes all squared steps, hence
at least $\eta^2 D_2/2$ by the separator. Therefore
\[
      D_2(T)\le C_{\rm init}+C_0\sum_{k<T,\ k\in\mathcal Y}
                                                   \mathcal E_k . \tag{2}
\]
Constants with subscript init may depend on trajectory and
step but are uniform in $T$. Other constants may depend on
data and fixed choices.

At a charged time take $j$ to be the larger readout,
$s=\operatorname{sgn}a_j$, $b=|a_l|$. By the
[sign and margin restrictions](HIGH-CANCELLATION.md#4-structure-at-every-remaining-charged-state)
all of $P$ is strictly correctly classified, the other
sign is $-s$, and the negative margins are exactly $D$.
In particular step 1 holds. With $U=|a_j|u_j$ and $V=b u_l$
the required strict margins on $P$ hold. Decrease both
intercepts sufficiently little to enforce strict inactive
signs if necessary. For the weak cone use the unperturbed
rows. The larger row's wrong height and the negative work give
\[
        \max_W U_i>\gamma A^2/2,\qquad
                   \sum_D V_i\le\xi A^2/\omega_* .             \tag{3}
\]
Here $\gamma$ is the fixed shallow-gate constant,
independent of $\xi$.

If (1) fails, $\max_W U_i\le C\sum_D V_i$ on the weak
cone. Indeed for each $w\in W$ this holds on each
generating ray with a finite common constant, since
a zero denominator forces $U_w=0$. Sum over rays as
in [the affine cone proof](FIXED-MASK-CONES.md#3-a-vanishing-exclusive-height-relative-to-the-shared-heights).
There are only finitely many mask orientations at fixed
length. Choose $\xi$ small enough to contradict (3) for
every failing cone, **before** fixing the constants in
(2) and the step bound. If no orientation passes, (2)
gives bounded $D_2$. If the independent contact condition
fails the same conclusion holds by its own argument.
Apply [the convergence implication](RESIDUAL-PERSISTENCE.md#4-what-a-nonconvergent-reversing-pair-would-require).
No intersection of two sets of times of different weights
has been assumed.

For nonnested masks passing step 1 in some orientation,
$R\ge\omega_*/2$ at **every** time. Indeed either an
exclusive set contains both labels or both nonempty
exclusive sets have the same single label. In the latter
case any sign pair except both that label makes an
exclusive mistake, and that equal-sign pair misclassifies
the opposite label on the union.

## 2. Long neighborhoods of the negative work

Keep the choices of §1. At a charged time $k$ set
$E=\mathcal E_k>0$, $A=A_k$, $b=|a_{l,k}|$ and
$Z=\max_{i\in D} z_{li,k}$, so
\[
          Z>\delta A,\qquad \omega_* b Z\le E\le b Z,
                        \qquad E\le\xi A^2 .                  \tag{4}
\]
Here $\delta>0$ is fixed by the exclusive-height theorem.

**Window claim.** For any $\lambda>0$ there are constants
$c,C>0$ and a positive step bound such that, except at
charged centers of total work at most $C_{\rm init}+\lambda D_2(T)$,
the following hold. Set $n=\lfloor c/\eta\rfloor$.
The ordinary window $J=[k-n,k+n]$ lies inside the horizon,
$b\le C\sqrt{\eta E}$ and $Z\ge C^{-1}\sqrt{E/\eta}$.
Throughout $J$ the larger readout keeps sign $s$ and
magnitude at least $A/2$, the other has magnitude at most
$A/4$, and $R_t\ge\omega_*/2$. At least nine tenths of
the pre-steps $t$ in $J$ satisfy, simultaneously,
\[
 \begin{split}
      0<-s a_{l,t}&\le C\sqrt{\eta E},&
         \|d_t\|&\le C\sqrt E,\\
      R_{j,t}&\le C\sqrt{\eta E}/A,&
      \sum_{i\in Q,\ y_i=-s}\beta_{i,t}z_{li,t}
                        &\ge \omega_* Z/8 .                    \tag{5}
 \end{split}
\]
In particular if $Q\setminus P$ has only label $s$,
then at each such step
\[
          \max_{w\in W} z_{lw,t}
               \ge c' AZ/\sqrt{\eta E}\ \ge c'' A/\eta .      \tag{6}
\]
The same conclusion holds if the contribution of correct
exclusive examples to the last sum in (5) is at most
$\omega_*Z/16$. By taking $\lambda<1/(2C_0)$ the remaining
centers alone still suffice in (2) with changed constants.

### A common budget for three estimates

Let $\kappa$ be from the
[residual-time pair inequality](FIXED-MASK-RESIDUAL-TIME.md).
Take the nonnegative per-step budget
\[
 B_t=\|d_t\|^2+\eta^{-1} R_t\min_h |a_{h,t}|^2+
      \sum_h a_{h,t}^2 R_{h,t}
            \sum_{\substack{0\le u<T\\|u-t|\le\kappa/\eta}} R_{h,u}.
\]
By both conclusions of that inequality and the imbalance
estimate, $\sum_{t<T}B_t\le C_{\rm init}+C D_2(T)$.
Indeed ordinary separation bounds residual-time separation
because $R\le1$. At centers $R_k\ge\omega_*/2$ by (4)
and the negative margin. Hence, with $M$ sufficiently
large depending on $\lambda$, discard the centers with
either
\[
           b^2>M\eta E\qquad\text{or}\qquad
            \sum_{t\in J\cap[0,T)} B_t>M(2n+1) E .
\]
The cost in total $E$ is at most
$C_{\rm init}+(\lambda/2)D_2(T)$ by the overlap at most
$2n+1$. This choice of $M$ is independent of $c$.
Also discard the incomplete windows. They cost at most
$2n\xi\max_{t\le T}\|\theta_t\|^2\le C_{\rm init}+C n\eta^2D_2(T)$
by [historical comparison](FIXED-MASK-RESIDUAL-TIME.md#3-removing-the-maximum-loss-term-on-reversing-paths).
This fits the remaining allowance at sufficiently small step.

On a retained window the displacement from the center
is at most
\[
   \eta\sqrt{(2n+1)\sum_J\|d_t\|^2}
               \le \eta(2n+1)\sqrt{ME}\le 3c\sqrt{M\xi}\,A.
\]
Choose $c>0$ small after fixing $M$, with $2c\le\kappa$.
Using $|a_{j,k}|\ge A/\sqrt2$ and $b\le\sqrt{M\eta E}$,
this proves the stated two magnitude bounds and sign
for row $j$. We can also keep the height at a maximizer
of $Z$ above $Z/2$ since inputs have bounded norm and
$Z>\delta A$. If row $l$ has sign $-s$ then $D$ gives
a negative margin. Otherwise $W$ does. Thus $R_t\ge\omega_*/2$
throughout the window, including for nested masks.

All ordered pairs of steps in $J$ are counted in the
budget. Consequently, writing $N=2n+1$,
\[
  (A^2/4)\Big(\sum_J R_{j,t}\Big)^2\le MNE,\quad
  \sum_J |a_{l,t}|^2\le (2/\omega_*)M\eta NE,\quad
  \sum_J\|d_t\|^2\le MNE.
\]
Markov's inequality with fixed large multipliers gives
the three upper estimates in (5) simultaneously on at
least nine tenths of $J$, since $N\ge c/\eta$. There
$R_{j,t}<\omega_*/2$ for small step, forcing strict
correctness throughout $P$ and thus the partner sign
$-s$. At the selected input in $D$ its opposing pressure
is at least $\omega_* Z/4$. Since
$Z\ge E/b\ge\sqrt{E/(M\eta)}$, the partner derivative,
bounded by $\|d_t\|\le C\sqrt E$, has magnitude at most
$\omega_* Z/8$ for small step. This proves the last
inequality of (5). The part of its sum on $P$ is at
most $R_{j,t}\max_W z_{lw,t}$, giving (6).

## 3. Exact counts

Run `python -B verify_o8_hinge_masks.py`. Use the
[complete ray enumeration](FIXED-MASK-CONES.md#4-exact-enumeration-for-length-four)
for the 133 mixed masks and 99,903 candidate lines.
For each orientation test strict signs by positive
coverage of every required inequality on the weak
rays. For (1) retain just the rays vanishing on $D$
in the partner evaluation, and test positivity of
the first row on some member of $W$. This suffices
since each evaluation on $D$ is nonnegative.

| Best hinge stage over both orders and signs | Fail contact | Pass contact |
|---|---:|---:|
| Fail step 1 | 4,535 | 2,424 |
| Pass only step 1 | 2,310 | 1,194 |
| Pass through step 2 | 3,700 | 206 |
| Pass all three | 42 | 3,278 |

In this enumeration every pair passing both tests
also happens to have a common passing orientation.
The proof does not require this observation at other
lengths. The script also checks finite window overlap
and Cauchy–Schwarz calculations on 300 arrays. Neither
test proves that any surviving pair has a divergent
trajectory or determines the full probe limit.
