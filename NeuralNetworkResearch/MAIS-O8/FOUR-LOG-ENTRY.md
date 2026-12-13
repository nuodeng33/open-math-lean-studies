# O8 — a smaller entry threshold by choosing the endpoints of blocks

Use the original simultaneous update at positive diversity
and any fixed finite width, length $L\ge4$ and step $\eta>0$.
Write $N=\|\Theta\|$ and $\mu=\min_i F_i(\Theta)$, the
minimum signed training logit. Natural logarithms are used.

**Theorem.** There are finite constants $C_0,N_0$ depending
only on the fixed data, width and step such that the test
at a single vertex
\[
          N\ge N_0,\qquad
          \mu\ge 4\log N-\log\log N+C_0                        \tag{1}
\]
implies [positive-margin escape](POSITIVE-MARGIN-ESCAPE.md)
and [full directional convergence](DIRECTION-CONVERGENCE.md).
In particular $\mu\ge4\log N$ suffices at large enough norm.
The constants are not evaluated.

We retain the estimates of the [six-log argument](SIX-LOG-ENTRY.md)
but improve its averaged additive defect to the reciprocal
**square** of the block length. The block length will be
fixed from the entry vertex even if the norm grows later.

## 1. An improved defect

In the [relative gain estimate](RELATIVE-HIDDEN-GAIN.md)
assume $r_0,r_T\le K S/T$ for a fixed $K$ and
$S=\sum_{k<T}r_k$. Then for any $0<\xi<1$, at sufficiently
small coefficient errors,
\[
 F(w_T)-F(w_0)\ge
       (1-\xi)\|w_T-w_0\|^2/T-C_{\xi,K}/T .                 \tag{2}
\]
Indeed there is zero defect for $S$ above a fixed threshold
by §1 of that estimate. Otherwise the two endpoint values
differ by at most $B(r_0+r_T)\|w_T-w_0\|\le4KB^2 S^2/T$,
and the squared-displacement charge is at most $4B^2 S^2/T$.
The result includes zero mass.

Divide future pre-step indices starting at entry time
zero into bins of $n$ indices each. There are at most
$M=2^{mL^2}$ joint activation patterns. In each bin
choose a most frequent joint pattern, then a median
occurrence of it. If $n\ge8M$, each chosen time has
at least $n/(4M)$ occurrences of the same pattern
on either side within its bin. The interval between
consecutive chosen times has $n/(4M)\le T\le 2n$ steps.
It contains in its pre-steps at least $n/(4M)$ copies
of **each endpoint pattern**. Thus (2) applies to every
row at once with $K=8M$, using **any** fixed probability
weights on inputs for this block. Even though the last
vertex is not a pre-step, its pattern is represented in
the preceding portion of its own bin.

This argument requires no stopping-time property. The
actual deterministic update defines the entire trajectory,
and the estimates below are uniform over endpoints no
more than $2n$ steps ahead.

## 2. A sufficient block test

Keep the notation of [the short-block estimates](SIX-LOG-ENTRY.md#1-short-blocks-with-relative-errors).
Write $x=N^2$, $P=-\log\sum_i\omega_i e^{-F_i(\Theta)}$,
$W=P/x$, $\psi=\mu/x$, $C_*=\log(1/\omega_*)$.
There are constants $\delta>0$ small and $H>0$ large
such that at a selected start with $N$ sufficiently
large the following are sufficient for a strict increase
of $W$ by the next selected start:
\[
     3\log N\le\mu,\qquad \psi\le\psi_0,\qquad
     \Delta=xT\eta R\le\delta,\qquad T\psi\ge H,              \tag{3}
\]
where $R$ is the initial sum of logistic residuals,
$\psi_0=\omega_* /(16\sqrt2)$.

For detail, $\rho=T\eta R\le\delta/x$ and
$\rho=o(\psi)$ at large $N$. The first-exit estimate
and comparison of mean length with displacement in
§1 of that proof use just small $\Delta$. Its transverse
bound in §2 uses $\rho=o(\psi)$, $1/x=o(\psi)$ and
$\psi\le\psi_0$. Thus for $v=(\Theta_T/N-\Theta_0/N)/\rho$,
$A=\|v\|$ one has $A\ge(2+\nu)\psi$ with fixed $\nu>0$,
and every intermediate margin stays within one of its
initial value. In §3 the discrepancy between exponential
and logistic weights now costs $O(N^{-3}A)=o(A^2)$.
Use (2) on its large-readout rows after fixing small
$\xi$. The loss per such row after scaling back is at
most $C_{\xi,K}(a_j^0)^2/T^2$, with normalized starting
readouts. For the other rows the $O_\xi(\rho^2 A^2)$
cost is $o(A^2)$ directly. Consequently
\[
  \frac{N_T^2}{N^2}\frac{W_T-W}{\rho}
     \ge (1-\xi-O(\delta)-o(1))A^2-2W A-C_{\xi,K}/T^2 .
\]
Here $2W/A\le (2+o(1))/(2+\nu)$. Choose $\xi,\delta$
sufficiently small in that order, and then choose $H$
large, using $T^2 A^2\ge(2+\nu)^2H^2$. This proves
the sufficient test. The use of the big and small
readout split needs no sign assumption between blocks.

## 3. Fixing the bin size at entry

Let $D$ be the entry norm in (1), $D>e$. Choose
\[
                  n=\lceil J D^2/\log D\rceil
\]
with $J$ sufficiently large depending on $H,M$.
We choose $C_0$ sufficiently large **after** $J$.
Enlarge the lower threshold on $D$ as needed. Throughout,
the function $b(N)=4\log N-\log\log N+C_0-2$
is positive and $b(N)/N^2$ decreases for $N\ge D$.

Over the initial $2n$ steps the smallness bound for
the first-exit argument is supplied by
\[
  2n D^2\eta R_{\rm in}
        \le 2n D^2\eta e^{-C_0}(\log D) D^{-4}
        \le 4J\eta e^{-C_0}.
\]
Hence the initial incomplete interval up to the first
median loses at most one in raw minimum margin and
increases the squared norm by a factor at most
$1+C/D^2$, by the same short-block estimate. All
intermediate margins stay positive and the norm does
not decrease. At the first selected vertex, therefore,
\[
                  W\ge b(D)/D^2,                              \tag{4}
\]
since $(1+C/D^2)b(D)\le b(D)+1$ for large $D$.

As long as (4) holds at selected starts with $N\ge D$,
$P\ge b(N)$, so
$\mu\ge b(N)-C_*\ge3\log N$. Moreover
\[
 \psi\ge (b(D)-C_*)/D^2\ge3\log D/D^2,\qquad
 T\psi\ge 3J/(4M).
\]
For **any** duration up to $2n$,
\[
 N^2 T\eta R \le
     2n\eta e^{2+C_*-C_0}\frac{\log N}{N^2}
                        \le 4J\eta e^{2+C_*-C_0}.
\]
The choices of $J,C_0$ ensure the last two tests in (3).
Thus the current block preserves (4) and norm monotonicity
until we directly enter the positive normalized-margin
regime. If this never occurs the norm diverges, since
otherwise the exact squared-norm increment is bounded
below by a positive constant from the margin lower bound
and bounded logits. At the selected starts (4) now
supplies a subsequence with normalized margins bounded
below by a fixed positive number. This proves (1).

## 4. Checks

An independent AI review checked the block inequality,
initial incomplete interval and order of the constants.
The rational replay `python -B verify_o8_four_log_entry.py`
checks 60 intervals with 150 row endpoint tests, including
53 intervals with different endpoint patterns. It checks
372 algebraic size comparisons using rational scale values.
These test the median construction and rounding estimates,
not a numerical value of the unknown norm threshold.
