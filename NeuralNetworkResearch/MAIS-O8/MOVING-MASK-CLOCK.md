# O8 — one residual clock across changes of activation

Use the simultaneous positive-diversity iteration and notation of
[the residual-time estimate](FIXED-MASK-RESIDUAL-TIME.md).
The rows may change masks arbitrarily, including at the same step
as readout reversals. Fix a nonempty set $I$ containing every
input active on the considered trajectory. The full grid always
works. It is enough that all inputs outside $I$ stay inactive.
Use $I$ for the whole clock, including times when some or all of
its inputs have no active row.

Write $U_{ji}=u_j\cdot x_i$, $z_{ji}=[U_{ji}]_+$,
$m_i=y_i\sum_j a_j z_{ji}$, $\beta_i=\omega_i/(1+e^{m_i})$,
\[
 R_j=\sum_{U_{ji}>0}\beta_i,\qquad
 R^I=\sum_{i\in I}\beta_i,\qquad f_j=|a_j|R_j,\qquad
 D_2=\sum_{k<T,j} f_{j,k}^2.
\]
On the horizon $0\le k<T$ use
\[
  K\ge1/\omega_*,\quad
  \ell_k=\sum_{i\in I}\omega_i\log(1+e^{-m_{i,k}}),\quad
  \Psi_k=-K^{-1}\log(e^{K\ell_k}-1),\quad
  p_k=1-e^{-K\ell_k},\quad \tau_k=\sum_{l<k}p_l ,
\]
where $\omega_*=\min_i\omega_i$. Thus $R^I\le p\le K R^I$
and $p\le1$. This clock can be much faster than one
counting only active inputs. Choose $N=c/\eta\ge16$
for a fixed sufficiently small data constant $c$.

For each terminal pre-step $t$ let $H_{ji,t}$ be the
largest $|U_{ji,s}|$ at an earlier pre-step $s\ge0$
with $\tau_t-\tau_s\le N+1$ and a different strict
activity bit on this gate. Take zero if none. Define
\[
      E_{j,t}=\sum_{i\in I}\beta_{i,t}[y_i a_{j,t}]_+ H_{ji,t},
               \qquad \mathcal B=\eta^{-1}\sum_{j,t<T} E_{j,t}.    \tag{1}
\]
Only correct terminal labels cost anything. On a newly
active gate the distance is from the **inactive** side.
On a recently closed gate it is from the active side.
A hundred recrossings do not introduce a hundred summands
at the same terminal time.

**Theorem.** For two infinitely reversing survivors with
nonzero finite-time readouts and sufficiently small step,
\[
 \sum_{j,k<T} a_{j,k}^2 R_{j,k}
            \sum_{\substack{l<T\\|\tau_{l+1}-\tau_{k+1}|\le N/2}}R_{j,l}
         \le C_{\rm init}+C (D_2+\mathcal B).                    \tag{2}
\]
Constants outside the initial term depend on the data
and fixed clock choices, not on the step, horizon or
number of changes. If in addition
\[
                        \sum_j R_{j,k}\ge \gamma p_k           \tag{3}
\]
throughout, for fixed $\gamma>0$, then
\[
 \sum_{k<T}p_k\min_j a_{j,k}^2
          \le C_{\rm init}+C_\gamma\eta(D_2+\mathcal B).         \tag{4}
\]
Condition (3) holds when the active union stays $I$,
even if all the individual masks change. It also holds
if some active example always has margin bounded above
by a prescribed constant.

One consequence of (2) requires no separate (3).
Suppose that $\mathcal B\le C_{\rm init}+C_1 D_2$
and that, along arbitrarily large horizons, a fraction
at least $\mu>0$ of $D_2$ occurs at row-times whose
inner sum in (2) is at least $\lambda/\eta$. For
sufficiently small step depending also on $C_1,\mu,\lambda$
there is convergence to a finite balanced zero-readout
endpoint. An example of a sufficient condition on the
switches is
\[
       H_{ji,t}\le C_1\eta |a_{j,t}|R_{j,t}^2
       \quad\text{when } y_i a_{j,t}>0,                        \tag{5}
\]
since the $\beta$ sum is at most one. On gates active
at $t$ one power of $R_{j,t}$ in (5) can be dropped.
The aggregate condition permits exceptions to (5).
This argument does not require a finite number of
activation changes.

## 1. A terminal error in the variable-time identity

The exact concavity of $\Psi$ as a function of the
margins uses only $I$ and the fixed weights. Put
$\theta=(a,u)$, $d_t=(\theta_{t+1}-\theta_t)/\eta$,
$V=\sum_{t<T}\|d_t\|^2$ and $B=2L+1$.
For two pre-steps in the range of (1), the
[terminal linearization identity](RESIDUAL-PERSISTENCE.md#1-the-sign-of-the-gate-error)
gives
\[
 \Psi_t-\Psi_s\ge
       \frac{d_t}{p_t}\cdot(\theta_t-\theta_s)
      - B\|\theta_t-\theta_s\|^2-\frac{\sum_j E_{j,t}}{p_t}.   \tag{6}
\]
Indeed the product correction uses the Lipschitz bound
on the gate and $R^I_t/p_t\le1$. The remaining difference
between the actual gate change and its terminal
linearization equals $-|U_{ji,s}|$ on differing bits
and zero on equal bits. This includes exact gate ties.
In particular a sign change does not require an absolute
value on the terminal signed readout coefficient.
The same proof permits replacing $\sum_j E_{j,t}$
by the maximum, including zero, over the allowed $s$
of the **signed sum**
\[
       \sum_{i,j}\beta_{i,t} y_i a_{j,t}
                        |U_{ji,s}|\,\mathbf1_{\{\text{bits differ}\}} .
\]
This uses a common earlier state and allows cancellations.

Write $H(x)=\sum_{\tau_{k+1}\le x,\ k<T}d_k$ and
$X_b=\int_{\mathbb R}\|H(x)-H(x-b)\|^2\,dx$,
$X_*=\max_{0\le b\le N} X_b$. In the
[variable-mesh identity](FIXED-MASK-RESIDUAL-TIME.md#2-a-variable-mesh-square-identity)
test (6) between $x$ in the terminal cell and
$x-y$ with $0\le y\le b\le N$, extending the negative
times by the initial state. The earlier cell starts
at most $N+1$ before the terminal cell start since
the mesh is at most one. For each terminal cell the
new error in the integral divided by $\eta$ is at most
\[
 \frac1\eta\,p_t b\frac{\sum_j E_{j,t}}{p_t}.
\]
The cell factor cancels even when $p_t$ is tiny. Summing,
with $U=\max_{t<T}(\Psi_t-\Psi_0)$, gives
\[
 X_b/2\le bV/2+b^2 U/(2\eta)+B\eta bX_*+\sqrt{V X_b}
                                                       +b\mathcal B .
\]
Taking the maximum and absorbing as before shows
$X_*\le C(N V+N^2 U/\eta+N\mathcal B)$.
Up to this point the argument permits any finite width.

The [historical comparison](FIXED-MASK-RESIDUAL-TIME.md#3-removing-the-maximum-loss-term-on-reversing-paths)
uses only the imbalance identity, the two-reversal
record theorem and the pointwise bound on $\Psi$.
None requires constancy of the individual masks.
It gives $V\le C_{\rm init}+C D_2$ and
$U\le C_{\rm init}+C\eta^2D_2$. Thus
\[
                        X_*\le C_{\rm init}+CN(D_2+\mathcal B).
\]
The [positive row pair proof](FIXED-MASK-RESIDUAL-TIME.md#4-positive-row-sums-and-time-pairs)
uses $R_j\le p$ and the signed separator at each step,
both still valid. Its estimate $C X_*/N$ on pairs
within $N/2$ proves (2). Under (3) every full piece
in [the smaller-readout proof](FIXED-MASK-RESIDUAL-TIME.md#5-the-smaller-magnitude)
has one row with residual sum at least $\gamma N/16$.
The short horizon case uses just the historical bound.
The same proof gives (4). For the convergence assertion,
(2) yields
\[
                  (\mu\lambda/\eta)D_2
                  \le C_{\rm init}+C(1+C_1)D_2
\]
on the indicated horizons. Absorb, then use monotonicity
and [the finite endpoint implication](RESIDUAL-PERSISTENCE.md#4-what-a-nonconvergent-reversing-pair-would-require).

## 2. Application on the high blocks

Use the [radial block estimate](RADIAL-BLOCK-COST.md)
with all its original cutoffs and off-block tests.
Assume (3). For any fixed $\lambda>0$, at sufficiently
small step, its running charge on each chosen block
can be reduced to
\[
       \sum_{k\ \text{in block}}\eta\,a_{j,k}^2 R_{j,k}
             \mathbf1_{\{\text{inner sum of (2) below }\lambda/\eta\}}
\]
where $j$ is the larger readout in absolute value, at
the cost of adding **one** global term
$C_{\gamma,\lambda}\eta^3\mathcal B$ to the right
side of its final bound. In fact (4) pays all the
smaller-row residual terms before scaling, and (2)
times $\eta/\lambda$ pays the omitted larger ones.
The multiplier in the final estimate is $O(\eta^2)$.
Use $\sum S_k\ge\eta^2D_2/2$ to absorb $O(\eta^3 D_2)$.
This works even for one-step blocks. If the aggregate
condition $\mathcal B\le C_{\rm init}+C_1 D_2$ holds,
the extra term too can be absorbed after decreasing
the step threshold. Without (3) the same large-occupancy
removal using (2) works on either row regardless of
its readout size.

Alternatively partition by changes to the **union**
alone, using each run's own $I$. Then
[(9) and (10) of the fixed-mask estimate](FIXED-MASK-RESIDUAL-TIME.md#7-a-cost-for-changing-masks)
hold with $D_2$ replaced on the right by $D_2+\sum_J\mathcal B_J$,
where (1) is taken separately on each union run.
Indeed use the finite $X_*$ bound of §1 with $V_J,U_J$
on that run. All estimates there use only pre-step
comparisons and the last update itself. As in that
proof sum the $V_J$ terms before using global imbalance.
This does not assume (3) in the full-grid clock.

The switching term is not bounded here. A recently
closed correct gate may have a large residual unrelated
to its row's remaining activity, as in
[the closure example](CORRECT-GATE-CLOSURE.md). One
can use the better of the earlier estimates and this
one for the given path. Run
`python -B verify_o8_moving_clock.py` for the finite
terminal comparisons and clock-window checks.
On 160 numerical paths the replay tested 16,800
pairs of times, including 4,604 with different masks.
It counted 964 correct entries and 7,442 correct
closures across individual gates. The proof of the
uniform estimates is analytic.
