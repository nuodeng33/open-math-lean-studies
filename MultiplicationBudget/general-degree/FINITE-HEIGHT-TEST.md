# Seven and twenty-two positive samples, with independent scalar responses

Use [MOVING-LABEL-32](MOVING-LABEL-32.md), [MOVING-LABEL-44](MOVING-LABEL-44.md) and [SECOND-JET](SECOND-JET.md), with
exactly their ordinary center and trial guards. Let $R\ge2$
bound all trial parameters, reciprocal guards and reciprocal
ordinary margins. Use either curve below, denoting it by $Y(t)$.
The center is not sampled.
$$
 \begin{array}{c|c|c|c}
 \text{curve}&\mathcal I&m=\max\mathcal I&N=1+|\mathcal I|\\\hline
 \text{MOVING-LABEL-32 (1)}&6,\ldots,11&11&7\\
 \text{MOVING-LABEL-44 (5)}
   &20,21,30,32,34,36,38,40,41,42,44,50,\ldots,59&59&22
 \end{array}
$$
Write $d_*$ for the distance, capped at one, from the weak $P$
to true products of two monic twelves plus old shifts at the
**trial** $V$. Take the closed graph $\mathcal G$ of all ordinary
genuine centered monic scalar outputs with heights
$q(u)=u/\sqrt{1+u^2}$, including all three charts at 32.
For $s=R^{-b}$ and $t_j=sj/N$ put
$$
 B_s=\min\left\{1,\min_{a\in[-1,1]}
         \max_{1\le j\le N}\operatorname{dist}_\infty
                            ((Y(t_j),a),\mathcal G)\right\}.
$$
For some fixed positive integers $b,c$ at both budgets,
$$
                  R^{-c}d_*\le B_s\le R^c d_* .                    \tag{1}
$$
Thus with the same weak product the two finite tests are
comparable with polynomial loss, even with unrelated auxiliary
data and completely independent respondents at every sample.

**Proof.** Write $\lesssim$ for a polynomial loss in $R$.
On ordinary balls of radius at least a reciprocal polynomial
about the centers, all fixed-order derivatives of genuine
branches, inverse separations of distinct heights and reciprocal
guards are polynomially bounded by ordinary continuation,
compactness and semialgebraic growth as in MOVING-LABEL-32
§4. Shrink by a further polynomial factor so each branch
moves less than one eighth of the center separation, taking
that separation to be one for lists of length below two.
Choose $b$ sufficiently large to keep the curves on $[0,s]$
inside half these balls.

On a genuine branch $i$ let
$$
 q(u_i(Y(t)))=a_{i0}+\sum_{\nu\in\mathcal I}a_{i\nu}t^\nu+r_i(t),
                 \qquad e_i=\max_{\nu\in\mathcal I}|a_{i\nu}|.
$$
The displayed powers exhaust all possible terms through $m$.
The chain rule, with $1/q'(u_i)$ polynomially bounded, lets
one use the original label in the jet tests at polynomial cost.
The linear reconstruction gives $d_*\lesssim e_i$ and,
crucially,
$$
                         |r_i(t)|\lesssim e_i t^{m+1}.              \tag{2}
$$
Indeed for sufficiently small $e_i$ the same reconstruction
gives a constant-label curve **through the same scalar center**
on sheet $i$, with polynomial coefficients differing from those
of $Y(t)$ by $\lesssim e_i$. At 32 use its actual C divisor
and twelve in the six columns of MOVING-LABEL-32 §§2,4.
At 44 use its actual prefix, operands and readout, the nearby
first mark and $b_i=-\lambda_B,\ \tau_i=\lambda_A-\lambda_B$
in MOVING-LABEL-44 (5). All these comparisons, including the
simultaneous shift derivative, follow from SECOND-JET §4 and
MOVING-LABEL-44 §9. In either case subtract the constant-height
composition. The chain rule and mean value theorem with
inverse derivatives through order $m+2$ give a bound
$\lesssim e_i$ on the derivative of order $m+1$ of the
difference, proving (2). When $e_i$ exceeds the chosen
reciprocal polynomial, the unscaled bounds suffice.

The matrix evaluating the powers $\{0\}\cup\mathcal I$ at
$j/N$ is invertible by Descartes' rule of signs. Applying its
fixed inverse and (2) gives, for every $a$,
$$
    s^m e_i\le C\max_j|q(u_i(Y(t_j)))-a|+C R^A e_i s^{m+1}.
$$
The constants are independent of $b$ once the curves lie in
the indicated balls. Increase $b$ to absorb the last term.
If $B_s$ is below a sufficiently small reciprocal polynomial,
all responders continue to the **same** true center sheet by
separation and the common height condition. This excludes
an empty center list as well. Returning to the nominal samples
costs $\lesssim B_s$ by the derivative bound. Thus
$d_*\lesssim e_i\lesssim s^{-m}B_s$. Larger $B_s$ are harmless
since $d_*\le1$.

For the opposite bound approximate $P$ at the same prefix by
a genuine product with old shift. Run the curve at that
replacement with common height $q(H_6)$. Its target errors
are at most polynomial times the product error by the formulas
for the curves, using the reciprocal guard on $\tau$ where
needed. No bound on the replacing factor sizes is used.
Take the infimum and use the cap outside the small-error case.
All constants can be absorbed by increasing $c$ since $R\ge2$.
