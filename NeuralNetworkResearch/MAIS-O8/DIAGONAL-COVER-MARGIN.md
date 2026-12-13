# O8 — a width-independent positive margin and a probe comparison

Use [the normalized escape argument](POSITIVE-MARGIN-ESCAPE.md)
at any fixed step and any finite width, with $L\ge4$ and
$0<\varepsilon\le1$.

**Theorem.** On any trajectory with a subsequence along which
the parameter norm $N$ tends to infinity and the normalized
minimum training margin stays bounded away from zero,
\[
       \liminf_k\psi(\theta_k)\ge\frac{\sqrt3}{8},\qquad
       \limsup_k\frac{f_{\Theta_k}(X_*)}{N_k^2}
                  \le-\frac{h}{h+1}\liminf_k\psi(\theta_k),
       \qquad X_*=(1,h,0),\quad h=\lceil L/2\rceil .            \tag{1}
\]
In the first assertion one can use $1/(j\sqrt3)$ instead
if all stationary accumulation points have at most $j$
nonzero rows. The threshold norm in the one-state entry
criterion can still depend on width.

## 1. Stationary rows

Write $x_i=(1,p,c)$, $y_i=\operatorname{sgn}(c-p)$.
At a positive stationary configuration of (4)–(5) in the
[escape proof](POSITIVE-MARGIN-ESCAPE.md#2-positive-subcritical-intervals),
let $\lambda_i$ be the limiting probability vector on
minimum-margin inputs, and $\lambda_{ji}\in[0,\lambda_i]$
the corresponding masked weights in row $j$. These
equal $\lambda_i$ at strict positive gates, zero at
strict negative gates. With $s=\operatorname{sgn} a_j$
on a nonzero row and $H_j=\sum_i y_i\lambda_{ji}x_i$,
\[
  2\psi u_j=a_j H_j,\qquad 2\psi a_j=u_j\cdot H_j .
\]
Thus a zero readout has zero hidden vector. Otherwise
$\|H_j\|=2\psi$ and $u_j$ is a positive multiple of
$sH_j$. Write $sH_j=(b,r,v)$, $D=s(v-r)$. Then
\[
       D=\sum_i|c_i-p_i|\lambda_{ji}
                         \ge\sum_i\lambda_{ji}\ge|b|,\qquad D>0 .
\]
The last strict sign uses $H_j\ne0$. Hence the total
matched-label mass served by this row satisfies
\[
        C_j=\sum_{i:y_i=s}\lambda_{ji}
                 \le (D+b)/2\le \sqrt3\,\psi .               \tag{2}
\]
The first inequality follows by adding the signed mass
to the total. The second uses the norm of $(1,-s,s)$.
Every input has a strictly positive gate with matching
readout sign by positive margin. Thus $\sum_j C_j\ge1$,
proving the assertion for a bounded number of nonzero rows.

## 2. Two rows suffice for each label

Fix a label $s$. Use $t=p+c$ and $d=s(c-p)\ge1$ on this
class. Each of the matching rows has gate sign equal
to the sign of
\[
                          2b+(r+v)t+Dd .                    \tag{3}
\]
For brevity put $M=r+v$. The $d=1$ points have odd
$t$ running from 1 for positive labels or 3 for negative
labels to $2L-1$ in increments of two. Every intermediate
even $t$ has $d\ge2$ and there are no $t$ outside this
range for the corresponding label.

Each row covers a prefix, suffix, full list or empty
list on those odd points by strict positivity in (3).
If any one covers the full list, it covers all intermediate
points by linear interpolation and the positive $D$.
Otherwise take a longest nonempty prefix and a longest
nonempty suffix. Both must exist and together they cover
all the odd points. For the suffix row $M>0$ and
$2b+M t_{\min}+D\le0$. Thus $b<-D/2$ and $M\le D$ by
$|b|\le D$. At any even $t$ bracketed by odd points
covered by different rows, with the left point covered
by the prefix row and the right by the suffix row, the
suffix row is strictly active since $D-M\ge0$.
When the same row covers both neighbors use interpolation.
This covers all inputs with this label.

For the suffix row of a two-row cover,
$4\psi^2=b^2+r^2+v^2\ge b^2+D^2/2\ge3D^2/4$.
Consequently $C_j\le D/4\le\psi/\sqrt3$ by (2).
For the prefix row, or the single covering row, (2)
already gives $\sqrt3\,\psi$. Thus
\[
   \sum_{i:y_i=s}\lambda_i\le
                (\sqrt3+1/\sqrt3)\psi .
\]
Adding over the two signs proves $1\le8\psi/\sqrt3$.
This uses strict coverage but does not assume that gates
on a boundary have zero weak weight.

## 3. Probe and passage to the trajectory

Let $\ell=1+1/h$ and $x=(1,h,1)$, a negative training
input. For every nonzero row,
\[
        (b,r,v)\cdot(x-\ell X_*)=sD-b/h .
\]
Its sign is $s$, using $h\ge2$. By positive homogeneity
and monotonicity of ReLU the row logit on $x$ is at least
$\ell$ times its probe logit. This comparison reverses
the inequality on hidden gates for a negative readout
when multiplied by that readout. The zero rows add nothing.
Hence $f_\theta(X_*)\le f_\theta(x)/\ell\le-\psi/\ell$.

For completeness, every subsequential limit direction
along the escaping trajectory is stationary. The compact
limiting-path argument of the escape proof shows that on
each compact positive interval of margins admitting no
stationary point the projected speed has a strictly positive
lower bound: the weak-weight conditions have closed graph,
so a vanishing sequence would supply such a point. One uses
the same upward passage estimate on this interval. For the
conclusion on **every** cluster point we can use the
[finite list of stationary levels](POSITIVE-MARGIN-LEVELS.md):
the normalized margin has a limit and a nonstationary cluster
point would force a strict gain on a short limiting path.
The unit sphere is compact and logits continuous, so the
stationary inequalities prove (1).

Run `python -B verify_o8_diagonal_cover.py`. The replay
checks 34,200 exact cone and probe inequalities and 3,384
two-row covers including 685 with adjacent prefix and
suffix. An independent AI audit checked the cover proof.
The replay does not assert that its test rows are stationary.
