# O8 — a one-tie switching estimate independent of length

Consider one training row at any $L\ge4$ and fixed positive
diversity. Consider the bounded, never-dead, eventually
positive-readout contribution in the
[all-length probe verdict](PROBE-TIES-ALL-LENGTHS.md#3-consequence-for-one-neuron).
The mask must change infinitely often, and the limit $(0,u)$
has nonnegative probe preactivation. We assume here that exactly
**one training input** $X$ is tied at $u$. For sufficiently
small fixed step, the event has measure zero at every rational
diversity. More generally it suffices that the slope fraction
below is rational. We do not require a common step over all
rational parameters.

## 1. Required gradient size

By the [finite potential](ALL-DIVERSITY-ORIGIN-MASKS.md)
and the [supporting endpoint exclusion](BOUNDED-OFFSETS-AND-DIAGONAL.md),
$X=(1,p,c)$ must be negative, $p>c$, and the strict active set
$J$ is nonempty. Write $u=(b,a,g)$,
$v=(0,-1,1)$ and use weights $w_i=1$ off the top and
$1+L(1-\varepsilon)/\varepsilon$ on the top. Thus $w_X=1$.
Set
\[
 G=\sum_{i\in J}w_i y_i x_i,\quad
 S=\sum_{i\in J}|c_i-p_i|,\quad
 m_X=X\cdot X,\quad \alpha=X\cdot G/m_X .
\]
We have $G\cdot u=0$ by the readout limit, so both labels
are present in $J$. We need $0\le\alpha\le1$: otherwise the
two possible limiting hidden gradients project with the same
strict sign on $X$, precluding recurrence. The transverse
component $G-\alpha X$ is nonzero since
$v\cdot(G-\alpha X)\ge S>0$.

**Claim.** On these data $S^2\ge8m_X$. In particular the
jump to transverse ratio in the
[rational switching notation](RATIONAL-SWITCH-RETURN.md#1-statement)
satisfies
\[
             k/h=\|X\|/\|G-\alpha X\|
                            \le\sqrt{2m_X}/S\le1/2 .           \tag{1}
\]

## 2. Reduction to lengths at most nine

We have $g<a$. Equality would tie the reflected input as
well. For $g>a$ an active negative gate is strictly smaller
than its positive reflection of at least equal weight. This
contradicts balance after summation, since all unpaired
inputs have positive label.

Assume $L>9$ and $S^2<8m_X$. If $a\ge0$ and $g\le0$,
take a strictly active positive point $(p_0,c_0)$.
For each $1\le j<L$ the negative point
$(t,t-j)$, $t=\max(p_0,j+1)$, is active: its position
is no smaller and its coin coordinate no larger. If
$a>g>0$, the nonnegative probe implies that every
negative point at position $L$ is active. In either
case $S\ge L(L-1)/2\ge4L>\sqrt{8m_X}$.

Thus $g<a<0$. Every point in
$[0,p]\times[1,c]$ off the diagonal except $(p,c)$
itself is strictly active. Its total distance sum
\[
             S_0=\sum_{j=1}^c\sum_{i=0}^p|i-j|-(p-c)
\]
is at most $S$. For $p\ge10$ the first row alone,
excluding its last position, gives
$1+(p-1)(p-2)/2\ge4p>\sqrt{8m_X}$.
For $2\le p\le9$ direct substitution leaves only
\[
         c=1,\ 2\le p\le8,\qquad
         c=2,\ p\in\{3,4\}.                                  \tag{2}
\]
Writing $\lambda=g/a>1$, strict activity requires
$i+\lambda j<p+\lambda c$. Hence $j<c+p\le9$.
There is no active input with $i\ge9$ either: this
would activate the entire coin-one row through position
nine (or already contradict the tie), giving $S\ge37$,
too large in (2).

Keep this same hidden vector at length nine. The strict
set, the single tie, all used relative weights and balance
are unchanged. The probe position only decreases, preserving
its nonnegative preactivation since $a<0$. Thus this would
give a counterexample at length nine.

## 3. Exact finite test and consequence

Run `python -B verify_o8_single_switch_size.py`. For each
negative input intersect its tie plane with the other tie
planes, enumerating every open sector between consecutive
rays as in [the affine test](BOUNDED-OFFSETS-AND-DIAGONAL.md).
The strict set is constant on each sector. Retain both labels
and $S^2<8m_X$. On the tie plane, balance forces the ray
to be one of the two orientations of $X\times G$ because
$G-\alpha X\ne0$ under the slope bounds. Multiply this
product by $\varepsilon$ so it is affine. For both signs
test all strict sector inequalities, the nonnegative probe
and the weak slope conditions by exact rational intersection
with $(0,1]$. No candidate survives.

| $L$ | Sectors | Both labels | Small $S$ among these | Feasible |
|---:|---:|---:|---:|---:|
| 4 | 124 | 90 | 26 | 0 |
| 5 | 308 | 242 | 30 | 0 |
| 6 | 638 | 523 | 40 | 0 |
| 7 | 1194 | 999 | 52 | 0 |
| 8 | 2054 | 1745 | 60 | 0 |
| 9 | 3316 | 2846 | 70 | 0 |

This proves (1). At a rational diversity the fraction
$\alpha$ is rational. Apply the [noncentral](RATIONAL-SWITCH-RETURN.md),
[symmetric](SYMMETRIC-SWITCH-RETURN.md) or
[central odd and endpoint](ODD-SWITCH-RETURN.md#6-zero-slopes-and-the-probability-consequence)
result as appropriate. This uses only finitely many
possible masks at the fixed data. The same argument
works at an irrational diversity if no strict top
gate is active, since $G$ then has integer coordinates.
This concerns the positive verdict. Negative-probe
rays were omitted from the finite test and the
argument does not exclude every bounded survivor.
