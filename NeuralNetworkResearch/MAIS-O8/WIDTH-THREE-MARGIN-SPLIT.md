# O8 — remaining strictly correct without escape at width three

Use the original positive-diversity problem with $L\ge4$,
width three and any fixed $\eta>0$. Discard finite
readout zeros, a Gaussian null set. Given $0<p<1$ there
is $\delta_p>0$ depending only on $p$ and the inputs
such that the following holds. Assume on a tail
\[
      \mu_k=\min_i F_{ik}>0,\qquad
      \tau_k=\eta\sum_i\omega_i/(1+\exp F_{ik})\le\delta_p .  \tag{1}
\]
In particular $\eta\le2\delta_p$ suffices for the second
condition. The cutoff is not evaluated numerically.

**Theorem.** If [escape](FOUR-LOG-ENTRY.md) fails, then
$x_k=\|\Theta_k\|^2=\Theta(\log k)$ and
\[
  \sum_{k\le n}^{\rm tail}\min\{\mu_k,(\log(k+2))^{-2}\}
                        =O((\log n)^p\log\log n).            \tag{2}
\]
For each $0<d<1$, on a set of iterations of natural
density one the training set splits into **two nonempty
parts**. Each signed logit in the first part is at least
$(1-d)\log k$, each in the second at most $k^{-1+d}$.
The split may vary. Thus the distance of the loss to
\[
              \left\{\log(2)\sum_{i\in J}\omega_i:
                  \varnothing\ne J\subsetneq\{1,\ldots,L^2\}\right\}
\]
tends to zero in density.

Consequently (1) and even a tail lower bound
$\mu_k\ge c/k$ for any $c>0$ suffice for escape.
So does $\mu_k\ge c/(k(\log k)^q)$ when $0\le q<1-p$,
by comparison of the partial sums in (2) to
$(\log n)^{1-q}$. At width two [eventual strict
accuracy alone](WIDTH-TWO-STRICT-ACCURACY.md) suffices
at an explicit small step.

## 1. A locked row is necessary

Discard any permanently inactive rows after their last
active steps. Inactivity on the full training set is
absorbing. These rows add a constant to $x$ and do not
change the other updates. At least two rows remain since
both labels occur. The remaining readout norm $A$ is
positive and nondecreasing by the readout square identity.
The full squared norm increases by
\[
          x'-x=4\sum_i w_i F_i+\|\Delta\Theta\|^2,\qquad
                      w_i=\eta\omega_i/(1+\exp F_i).
\]
Reset late enough for (1).

Use the [never-locked estimate](SQUARED-RESIDUAL-ESCAPE.md#1-rows-that-never-lock)
with $\delta_p\le1/(8(2B)^3)$. Suppose none of the
remaining rows locks. Write $D_n$ for the maximum of one,
their reset squared joint norm and their individual
imbalances from reset through $n$. Their squared norm
through $n$ is bounded by $C D_n$. On a geometric
readout band $M\le A\le(1+\delta)M$, using the fixed
band width from [the three-row estimate](THREE-REVERSER-ESCAPE.md#1-an-estimate-on-one-band),
we have $\sum_{k,j}r_{j,k}a_{j,k}^2\le C'D_n$
for the active masses $r_j$ of each row.
When only two rows remain, use [the two-row estimate](TWO-REVERSER-ESCAPE.md#1-a-finite-interval-estimate)
with no external inputs. Consequently on any band
$[l,n]$ or any single crossing step
\[
                         D_n-D_l\le C''\delta_p D_n.
\]
All constants and the band width are fixed before
choosing $\delta_p$ sufficiently small. The number of
bands and crossings through $n$ is at most
$C_0(1+\log(A_n/A_{\rm reset}))$. Taking $\delta_p$
small enough gives $D_n=O(A_n)$, whence $A_n^2\le C D_n$
forces boundedness. Now there are finitely many bands,
so $\sum r_j a_j^2<\infty$ for each remaining row.
Each $r_j$ is bounded below by a positive constant as
the parameters are bounded and the row is always live.
This contradicts the positive readout norm lower bound.

Let $U$ be the nonempty set of live rows that lock,
resetting again after their last entry. If $x$ were bounded, each live
row would have active mass bounded below. On any locked
row $t_j=\operatorname{sgn}(a_j)v\cdot u_j$ has increments
at least $t_j r_j/2$, then uniformly positive, a contradiction.
Thus $x\to\infty$ by monotonicity. A locked row need
not individually be unbounded for the argument. Call an input covered if active
on some $U$ row, and let $e$ be their total mass. Then
\[
                      \sum_{k<n}^{\rm tail} e_k
                                        \le C_1+C_2\log x_n . \tag{3}
\]
The coefficient $C_2$ is independent of the reset by
$\Delta\log t_j\ge r_j/4$ and $t_j^2\le 2x$.

## 2. The other rows

There are at most two remaining live rows. Define $D_n$
for them as before, with value one for an empty set.
At uncovered inputs their signed logits are strictly
positive. Taking covered inputs as external, the two-row
estimate yields $D_n-D_l\le C_3\delta_p D_n$ on every
interval with total $e$ at most one. This includes the
one-row case. Since $e\le1/2$, a greedy partition has
at most $1+2\sum e$ intervals. By (3), taking $\delta_p$
smaller if necessary, the complementary squared norm
including inactive rows satisfies
\[
                          x_{{\rm rest},n}=O(x_n^p).         \tag{4}
\]
The cone and interval constants are uniform in the step
bound. There is no assumption that $\tau_k$ tends to zero.

## 3. A logarithmic upper bound without a log-log factor

Fix a large horizon $n$ and a small constant $b>0$.
At each pre-step retain those locked rows with
$t_j\ge b\sqrt{x_n}$. Once retained, a row stays so.
At entry its squared norm is $O(b^2x_n)$, since the
cone controls the norm by $C t_j$ and $t'_j\le2t_j$.
For fixed $b$ and large $n$ no row starts above the
threshold at reset. The cumulative mass on inputs
touching a retained row is at most $C\log(2/b)$ by
the same log increments, now summed from the respective
entries. All omitted rows together have squared norm
at most $C b^2 x_n+O(x_n^p)$ throughout.

Sum the radial identities on retained rows, absorbing
their squared movement by half the terminal squared
norm as in [the radial estimate](SQUARED-RESIDUAL-ESCAPE.md#2-the-other-rows-cannot-account-for-the-growth-alone).
The retained signed output is zero at untouched inputs
and at most $F_i+C b^2 x_n+O(x_n^p)$ otherwise. For
$F_i>2\log(n+2)$ the total contribution of $w_i F_i$
through horizon $n$ is $O(1)$ by exponential decay.
Adding the terminal omitted norm yields
\[
 x_n\le C b^2 x_n+O(x_n^p)+O(1)
 +C\log(2/b)\big(\log(n+2)+C b^2 x_n+O(x_n^p)\big).
\]
Constants multiplying $b^2 x_n$ are independent of $b$.
Choose $b$ small, then $n$ large. This gives $x_n=O(\log n)$.
At least one input touches a locked live row at each step,
so $e_k\ge(\eta\omega_*/2)\exp(-B x_n)$ up to $n$
after reset. Here $\omega_*=\min_i\omega_i$. By (3)
this gives $x_n=\Omega(\log n)$.

## 4. The uncovered margins and the split

Sum the radial identities on the complementary rows,
dropping the nonnegative squared movements. On covered
inputs their signed outputs are bounded below by
$-B x_{\rm rest}$, and on uncovered inputs they give
the entire margin. Hence
\[
      \sum_{k\le n}^{\rm tail}\sum_{i\ {\rm uncovered}}w_{ik}F_{ik}
                       =O((\log n)^p\log\log n)              \tag{5}
\]
by (3) and (4). Under nonescape, $\mu_k<2\log x_k$
eventually. At a minimizing input the quantity $w_i F_i$
is bounded below by a positive constant times
$\min\{\mu_k,(\log(k+2))^{-2}\}$. For $\mu_k\le1$ this
follows from bounded logits at that input, and for
$\mu_k>1$ use $w_i\ge(\eta\omega_*/2)x_k^{-2}$.
If the minimizer is covered the latter mass bound alone
controls the truncated quantity by a constant times $e_k$.
Thus (3) and (5) prove (2).

On $n/2\le k\le n$, a covered input with
$F_i<(1-d)\log k$ costs at least $c n^{-1+d}$
in (3). An uncovered input with $F_i>k^{-1+d}$
costs at least $c' n^{-1+d}$ in (5). Indeed this is
immediate for $F_i\le1$, and otherwise
$F_i\le B x_{{\rm rest},k}=O((\log n)^p)$, giving
$w_i\ge n^{-o(1)}$. Thus only $o(n)$ steps in this
window violate the split. Dyadic summation gives density
one. The covered set is nonempty, and at all sufficiently
late steps obeying the split the uncovered set must also
be nonempty by $\mu_k<2\log x_k$. The finite-set loss
assertion follows by the logistic formula.

No trajectory exhibiting this alternative is constructed
here. The theorem does not prove that there is positive
probability of such behavior, nor that all strictly correct
width-three tails escape.
