# O8 — a quantitative multiscale loss inequality

Use the simultaneous ReLU logistic iteration of
[the two-time argument](AVERAGED-LOSS-WITHOUT-A-CAP.md).
We give a second, finite proof of its convergence alternative
and an explicit upper bound on the remaining weighted residuals.
No compactness or curvature assumptions enter the loss estimate.

Write $B=2L+1$. Reset to any time after the last death and omit
frozen rows. For $0\le n<T$ write
\[
 d_n=(g_n,(a_{j,n} h_{j,n})_j),\quad
  \theta_{n+1}=\theta_n+\eta d_n,\qquad
 R_{j,n}=\sum_{i:u_{j,n}\cdot x_i>0}\beta_{i,n}.
\]
Use
\[
 S=\sum_{n<T}\|a_n\|^2,\quad
 D=\sum_{n<T,j}a_{j,n}^2R_{j,n},\quad
 Q=\sum_{n<T}\|g_n\|^2,\quad V=\sum_{n<T}\|d_n\|^2 .
\]
All sums start at zero unless indicated. Thus $D\le S$.
Set $\mathcal L_0=\log2-G_0$, the actual starting loss.

**Theorem.** Take an integer $J\ge1$ and
$0<\eta\le 2^{-4J}$ such that $2^{-2J} B^2\le 1/8$.
For every finite width and every trajectory either the
surviving readouts are square summable and the parameters
converge to a balanced endpoint, or
\[
     \limsup_{T\to\infty}D/S
            \le \frac{4096 B^2(1+\log(J+1))}{J+1}.             \tag{1}
\]
Here $\log$ is natural. For $Q/S$ multiply the bound by $B^2$.
Thus this estimate is of order
$O_L(\log\log(1/\eta)/\log(1/\eta))$ with $J$ the largest
allowed integer, as $\eta\downarrow0$. The constant is
conservative. A bound above one can always be replaced by
one in (1).

## 1. At one lag

Use every $N=2^q$ for $J\le q\le2J$, let $M=2^{2J}$ and
$\delta=\eta M$. Extend the parameter sequence constantly
to negative times and set $d_k=0$ for $k<0$ and $k\ge T$.
No update outside $[0,T)$ is required. Put
\[
   X_N=\sum_{t\in\mathbb Z}\left\|
               \frac1{N+1}\sum_{k=t-N}^t d_k\right\|^2 .
\]
For a terminal time $0\le t<T$ and $s=t-l$, $1\le l\le N$,
the concavity comparison (2) of the two-time note gives
\[
 G_t-G_s\ge
 d_t\cdot(\theta_t-\theta_s)
   - B\|\Delta_{st}a\|\|\Delta_{st}u\|
   -\sum_{j,i}\omega_i |a_{j,t}|\,|u_{j,s}\cdot x_i|
                                       \mathbf1_{ji}(s,t).   \tag{2}
\]
Here $\Delta_{st}$ is the difference between the two times,
and $\mathbf1_{ji}$ indicates a difference between their
strict activation bits. To prove (2) replace $a_{j,s}$ by
$a_{j,t}$ in the activation difference, using ReLU Lipschitz
continuity and Cauchy–Schwarz over rows. Replacing the
activation difference by its terminal linearization then
costs the absolute initial preactivation times the change
of mask bit. Use $\beta_{i,t}\le\omega_i$. This also holds
at either zero with the original mask convention.

Sum (2) over $t,l$ and divide by $\eta(N+1)^2$.
The left side is at most $\mathcal L_0/\eta$ by telescoping
at each lag, since $G\le\log2$. The first term on the right
is exactly
\[
                 X_N/2-V/(2(N+1)).
\]
Indeed a pair of distinct indices at distance $l$ occurs
$N+1-l$ times in the square expansion, in each order.
The first error after normalization is bounded by $B\eta N V$.
For each lag the sum of squared displacements over terminal
times is at most $\eta^2 l^2 V$ by Cauchy–Schwarz and counting.
We obtain
\[
 \frac12 X_N\le\mathcal L_0/\eta+
             \left(\frac1{2(N+1)}+B\eta N\right)V+E_N,         \tag{3}
\]
where $E_N$ denotes the normalized final error of (2).
The contribution from $s<0$ to each $E_N$ is bounded
independently of $T$ by
$B\|u_0\|\max_{0\le t<M}\|a_t\|/\eta$, using the whole
trajectory for this finite prefix.

## 2. A gate pays only from its first change onwards

For each $j,s$ with $0\le s<T$ let
\[
 b_{j,s}=\max_{\substack{0\le k\le M\\s+k<T}}
             |a_{j,s+k}-a_{j,s}|,\qquad
 P_{j,s}=\max_{1\le l\le\min(M,T-s)}
             \frac1l\sum_{k=s}^{s+l-1}R_{j,k}.
\]
The update and Cauchy–Schwarz give
$\sum b_{j,s}^2\le\delta^2 Q$ by counting the possible
starts for each increment.

For a fixed gate $j,i$ at $s$, only consider the case where
its bit changes at some later state before $T$ within $M$
steps. Write $d\ge1$ for the first such lag. The distance
to the switching plane along the input functional is at most
\[
  |u_{j,s}\cdot x_i|\le B^2\eta
       (|a_{j,s}|+b_{j,s}) d P_{j,s} .
\]
This uses only the actual pre-step residuals up to the first
change. At a given scale $N\ge d$ there are at most $N$ possible
terminal times, and $\sum_{N\ge d}1/N\le2/d$ on these dyadic
scales. Thus, including arbitrary later recrossings,
\[
             \sum_N E_N\le C_0+
                    4B^2\big(\sum_{j,s}a_{j,s}^2 P_{j,s}
                                     +\delta^2 Q\big).          \tag{4}
\]
The constants with subscript zero can depend on the step,
initial prefix and $J$ but are independent of $T$.
This argument uses only $\sum_i\omega_i=1$ when summing
over inputs. It does not charge once for every word of masks.

### A weighted maximal estimate

For $0<z\le1$ we have
\[
       \sum_{j,s:P_{j,s}\ge z} a_{j,s}^2
                    \le \min(S,(4D+6\delta^2 Q)/z).            \tag{5}
\]
For a given row take the earliest uncovered qualifying start
and an interval $I$ of length $l\le M$ realizing the threshold
there. Continue beyond its end, obtaining disjoint intervals
covering every qualifying start in that row. If $s$ starts
such an interval, write $e_I=\sum_{k\in I}(a_{j,k}-a_{j,s})^2$.
Then
\[
 \sum_{k\in I}a_{j,k}^2\le2l a_{j,s}^2+2e_I,\qquad
 z l a_{j,s}^2\le 2\sum_{k\in I} a_{j,k}^2 R_{j,k}+2e_I .
\]
The second inequality uses $R_{j,k}\le1$.
Since $e_I\le\delta^2\sum_{k\in I}g_{j,k}^2$,
summing proves (5). Integrating in $z$ gives, for $S>0$,
\[
       \sum_{j,s}a_{j,s}^2P_{j,s}
         \le S\,\Phi\big((4D+6\delta^2 Q)/S\big),              \tag{6}
\]
where $\Phi(x)=x(1+\log(1/x))$ for $0<x<1$,
$\Phi(0)=0$ and $\Phi(x)=1$ for $x\ge1$.

## 3. A lower bound on every moving average

Test the moving averages defining $X_N$ against a vector whose
readout part is zero and whose $j$-th hidden part at time $t$
is $a_{j,\min(t,T-1)}v$ for $0\le t<T+N$, zero otherwise.
Its squared norm over all times equals
$2(S+N\|a_{T-1}\|^2)$. At delay zero the sum of the inner
products with $d_k$ is at least $D$, since $v\cdot h_{j,k}$
is at least $R_{j,k}$. Using the test at delay $l\le N$
in place of delay zero loses at most
$L\delta\sqrt{D Q}$ by $v\cdot h_{j,k}\le L R_{j,k}$,
the bound on the $b_{j,k}$, and Cauchy–Schwarz.
Averaging the delays gives
\[
       \sqrt{2(S+N\|a_{T-1}\|^2)X_N}
                             \ge D-L\delta\sqrt{D Q}.           \tag{7}
\]

By the imbalance argument in (8) of the
[two-time note](AVERAGED-LOSS-WITHOUT-A-CAP.md#4-summing-with-an-unrestricted-starting-state),
\[
 Q\le C_0+B^2 D,\qquad V\le C_0+2B^2 D,\qquad
 \|a_{T-1}\|^2\le C'_0+\eta(1+2B^2)S .
\]
If $S$ stays bounded, the convergence argument there applies
word for word. Otherwise take any sequence $T\to\infty$ on
which $D/S\to d>0$. Since $\delta B^2\le1/8$, (7) gives
$\liminf X_N/S\ge d^2/16$ at every one of the $J+1$ scales.
In fact the right side divided by $S$ has lower limit at
least $7d/8$ and the factor $2(S+N\|a_{T-1}\|^2)/S$ has
upper limit at most four.

Sum (3), divide by $S$ and use (4) and (6). We have
$\sum_N(1/(2(N+1))+B\eta N)\le2^{-J}+2B\delta\le2$
and $4+6\delta^2B^2\le5$. Thus
\[
 \frac{(J+1)d^2}{32}
    \le 4 B^2 d+4B^2(\Phi(5d)+\delta^2B^2d)
    \le 28 B^2 d(1+\log(1/d)).
\]
If $d<1/(J+1)$ the desired estimate holds already.
Otherwise divide by $d$ and use $\log(1/d)\le\log(J+1)$.
This proves (1), with slack. In particular the finite proof
is uniform over all widths and all initial states.

## 4. What the bound excludes

For $H$ fixed and $w_*=\min_i\omega_i$, a surviving row
with at least one active margin at most $H$ has
$R_j\ge w_* /(1+\exp H)$. Hence on any nonconverging path
the upper limit of the fraction of squared readout weight
on such row-times is at most the right side of (1) multiplied
by $(1+\exp H)/w_*$. The same holds on unbounded paths.
For example one may let $H=\tfrac12\log(J+1)$ and the
resulting fraction still tends to zero as $J\to\infty$.
This is a restriction on the remaining trajectories. It does
not exclude intermittent activity with mostly large positive
margins or prove a verdict when a limiting logit is zero.

## 5. Checks

Run `python -B verify_o8_dyadic_loss.py` for 1,228 exact
square expansions, 930 first-switch charges and 4,171
weighted maximal tests. The separate floating-point test
checks 7,680 two-time inequalities on actual logistic updates,
including 3,201 gate disagreements. Independent AI review
checked the finite estimates, the constants and the limiting
argument, as well as the separate compactness proof. The
replays alone do not prove the asymptotic assertions.
