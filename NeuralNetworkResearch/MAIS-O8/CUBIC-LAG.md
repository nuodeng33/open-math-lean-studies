# O8 — a cubic condition for lagged hidden work

Use the [lagged-gain notation](LAGGED-DEEP-GAIN.md) at any
fixed finite width. The data have $0<\varepsilon\le1$, $L\ge4$.
Let
\[
 Q=\sum_{k<n}\|g_k\|^2,\quad d_{2,k}=\sum_j a_{j,k}^2R_{j,k}^2,
 \quad E=\sum_{k<n}d_{2,k},\qquad D=\sum_{k<n,j}a_{j,k}^2R_{j,k}.
\]
These sums and the deep charge $D_d$ of that proof are unscaled.
Use $W_{j,k}=a_{j,k}\sum_i y_i\beta_{i,k}\Delta z_{ji,k}$
and $W=\sum_{k<n,j} W_{j,k}$. In particular $\Delta a=\eta g$,
$A=\|a\|$ and $\|\Delta z_i\|\le B^2\eta \sqrt{d_2}$.

**Lemma.** Suppose $A\le H$, $H\ge1$ throughout, $N$ a sufficiently
large integer, $0<\gamma\le1$ the deep cutoff. If
\[
             \eta H^2 N^3\le c,\qquad 0<\eta N\le c\gamma,
\]
then
\[
 \begin{split}
 W/\eta &\le (\log2-G_0)/\eta+C N H^2+C(Q+E)/N,\\
 W/\eta &\ge c' D_d-C(Q+D)/N-C N(A_0^2+A_n^2).                \tag{1}
 \end{split}
\]
No bound on the initial or final readout derivative is required.
Here $\log2-G_0$ is the initial loss. The lemma improves the
fourth power of the lag parameter in the earlier estimates
while preserving the endpoint refinement used in
[the readout-only proof](POLYNOMIAL-READOUT.md).

## 1. Upper bound by direct comparisons over each lag

For $t=k+r<n$, $1\le r\le N$, put
\[
 J_{k,t}=\sum_i(\beta_{i,k}-\beta_{i,t})(m_{i,t}-m_{i,k}).
\]
Use the monotonicity and product identity from
[the single-step argument](LAGGED-DEEP-GAIN.md#1-lagged-loss-comparisons)
now between the two endpoints. Write
$U=\sum_{k\le l<t}\sqrt{q_l}$, $V=\sum_{k\le l<t}\sqrt{d_{2,l}}$,
$q_l=\|g_l\|^2$. We get
\[
 \begin{split}
 4\sum_i(\sqrt{\beta_{i,k}}-\sqrt{\beta_{i,t}})^2
   &\le J_{k,t}\\
   &\le \eta U(\sqrt{q_k}+\sqrt{q_t})
       + C\eta V(\eta U+H\sqrt{J_{k,t}}).
 \end{split}
\]
Indeed the activation changes are bounded by $B^2\eta V$
and the readout change by $\eta U$. Absorb half the $J$
by Young's inequality. At fixed lag $r$ the sums of $U^2$
and $V^2$ over all possible starts are at most $r^2 Q$
and $r^2 E$, respectively. Therefore
\[
       \sum_{k:k+r<n}J_{k,k+r}
               \le C\left(\eta r Q+\eta^2 H^2 r^2(Q+E)\right).
                                                                  \tag{2}
\]

As in that proof, at each $t<n$, $1\le h\le N$ use the terminal
loss tangent with $s=\max(0,t-h)$. For each $k\in[s,t)$
replace $\beta_{i,t}a_s$ by $\beta_{i,k}a_k$ against
$y_i\Delta z_{i,k}/\eta$. The error from replacing $a_s$ first
costs at most
\[
      C\eta\left(\sum_{s\le l<t}\sqrt{q_l}\right)\sqrt{d_{2,k}}.
\]
For each $h$ and each $r=t-k\le h$ this sums over $t$ to at
most $C\eta h\sqrt{QE}$. The remaining error in that sum costs
at most $C H\sqrt{E\sum_k J_{k,k+r}}$ by Cauchy–Schwarz.
There are $N(N+1)/2$ choices of $(h,r)$ and we divide by
that same factor. Hence the total normalized error is at most
\[
       C\left(H\sqrt{\eta N}+\eta H^2 N\right)(Q+E)
            \le C'(Q+E)/N .
\]
Use the original lagged square identity, endpoint loss telescope
and $O(NH^2)$ incomplete multiplicity bound. This proves the
first line of (1).

## 2. Lower bound with a discard threshold depending on active mass

Keep the same median-cut intervals of length $T\asymp N$ for
each hidden row. On one such interval $[a,b)$ of row $j$
write
\[
 M=\max_{a\le k<b}|a_{j,k}|,\quad S=\sum_{a\le k<b}R_{j,k},
                     \quad Q_I=\sum_{a\le k\le b}q_k .
\]
The right cut $b$ is a pre-step of the full segment.
Both absolute hidden gain divided by $\eta$ and deep charge
on this row cost $O(M^2 S)$. Therefore discard
\[
                         Q_I>T H^2(S+1)
\]
at cost $C Q_I/T$. As before, pre-step readout diameter above
$\epsilon M$ on that row costs $C_\epsilon\eta^2 T^2 Q_I$
by Cauchy–Schwarz, still at most $C'Q_I/T$. Omit $M=0$.
Choose $\epsilon$ small. In all remaining intervals magnitudes
are at least $M/2$ with one sign, denoted by $s$.

By the consecutive instance of (2) on the interval,
\[
 \sum_{k=a}^{b-1}\sum_i
    (\sqrt{\beta_{i,k+1}}-\sqrt{\beta_{i,k}})^2
     \le C\eta(Q_I+TH^2)\le C'\eta T H^2(S+1).
\]
Thus the total variation of each square root is at most
$\kappa\sqrt{(S+1)/T}$ with $\kappa$ arbitrarily small by the
cubic step condition. Take the reference $b_i$ equal to the
mean residual on active pre-steps of this row, or the initial
residual when never active. The active masses $r_k^*$ in these
weights have sum $S$ over pre-steps and satisfy
$r_a^*,r_b^*\le C S/T$ by the cut multiplicity. In particular,
\[
 |\beta_{i,k}-b_i|
     \le \epsilon b_i+C_\epsilon\kappa^2(S+1)/T .
\]

The [arc lemma with errors](WEIGHTED-HEIGHT-DRIFT.md#4-allowing-a-small-additive-error-in-the-arc-argument)
still holds for sufficiently small relative perturbations,
$S\ge S_0$, and total additive error at most $\epsilon_* S$
for sufficiently small fixed $\epsilon_*>0$. Indeed if no
such constants exist, take violating sequences with both
tolerances tending to zero and $S\to\infty$. The normalized
interpolants after subtracting errors differ at the actual
vertices by at most $\epsilon_*\to0$. Thus all strict regions
give exactly the same limiting densities, with the same
velocity and separator. The larger-than-mean classes still
vanish at the actual endpoints by the endpoint mass bounds,
and on the remaining classes the normalized endpoint error
tends to zero. The same limiting gain at least $1/2$
contradicts gain below $1/4$ in units of $S^2/T$.

Apply this to $w_k=u_{j,k}/(\eta M)$. Splitting the residual
errors into relative and additive parts gives total additive
error at most $C_\epsilon\kappa^2(S+1)$ and relative error
at most $3\epsilon$. For $S\ge S_0\ge1$ this fits the new
lemma by choosing $\epsilon$ then $\kappa$. The reference
gain is for $F(w)=\sum_i s y_i b_i [x_i\cdot w]_+$.

For clarity check the [summation by parts](LAGGED-DEEP-GAIN.md#2-lower-estimate-using-the-hidden-paths)
with the new tolerance. Compare the actual hidden gain divided
by $\eta M^2$ to $(|a_{j,a}|/M)(F(w_b)-F(w_a))$.
The endpoints cost at most
\[
  C S(\kappa\sqrt{S(S+1)}+\kappa^2(S+1))/T
\]
by the endpoint masses. Only the union of the masks at $k,b$
matters for the difference of coefficients between $k-1,k$.
On these unions the sum over $i,k$ of
$(\sqrt{b_i}+\kappa\sqrt{(S+1)/T})^2$ is $O(S+1)$.
Thus the residual differences cost at most
\[
 C S\sqrt{S+1}\sqrt{\eta T H^2(S+1)}
        \le C'\kappa S(S+1)/T .
\]
The readout differences still cost $C\eta S\sqrt{TQ_I}/M$.
By Young's inequality the full error is at most
$\mu S(S+1)/T+C_\mu\eta^2 T^2 Q_I/M^2$ for any fixed small
$\mu>0$ at sufficiently small step.

The union of inputs ever deep on these pre-steps stays active
throughout, by $B^2\eta T<\gamma/2$, and so has reference
mass at most $S/T$. Its actual mass is at most $C(S+1)/T$
per step. Hence the deep sum on this row is at most
$C M^2 S(S+1)/T$. For $S\ge S_0$ use the positive reference
gain. For $S<S_0$ the absolute reference gain is $O(S^2/T)$
by the endpoint masses, so $CM^2 S/T$ pays the error and
deep terms apart from the $Q_I$ cost. Sum as in the earlier
proof, using $|a_j|\ge M/2$ on the retained intervals.
The uncovered endpoint charge is the one in
[the readout-only proof](POLYNOMIAL-READOUT.md#1-sums-and-the-two-estimates-of-hidden-work).
This proves the second line of (1).

The finite lag comparison algebra can be checked with
`python -B verify_o8_lagged_gain.py`. The uniform arc limit
and parameter choices here are classical estimates.
