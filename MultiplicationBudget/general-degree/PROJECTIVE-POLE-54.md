# A winding test through the entire projective third-space family of history 54

Use [POLE-FOLD-54](POLE-FOLD-54.md) and [JOINT-PLANE-56](JOINT-PLANE-56.md). Write
$$
 K=(N_7,\ldots,N_{54}),\qquad (a,b,A,B)=(N_6,N_5,N_4,N_3).
$$
The test below eliminates the need to find, pair, orient or
continue the individual poles at $q=0$. It also eliminates any
truncation in the third-register coefficient of history 54.
The hypothesis that remains is control of an isolating boundary
in the other parameters. It need not apply to every component.

The central map $f(z)=(f_K(z),f_b(z),f_a(z))$ is that of
JOINT-PLANE-56 with $L=X^3$, now ordering the 50 high coordinates
as indicated. Its 49 parameters include the slope $t=z_0$
and the positive squared spacing $z_{30}$. At a regular value
$K$, every compact component of $f_K^{-1}(K)$ away from the
guards is a circle. Orient it by taking the 48 high equations
first. We use the ordinary winding number of
$$
                            (f_a,f_b)
$$
around $(a,b)$, even for nonsimple image curves.

## 1. A real projective continuation with no cutoff on the third pivot

Let $x^2+y^2=1,\ y\ge0$ and run the semicircle from $(1,0)$
to $(-1,0)$. Write the parameter as $\theta$ from $0$ to
$\pi$. Define
$$
 \begin{aligned}
  Q&=X^4+tX^3,\quad D=X^6-2tX^5,\quad L=xX^3+yD,\\
  H&=X^{10}-tX^9+z_1X^8+z_2X^7+z_3(xX^6-yX^3)+z_4 X^5 .
 \end{aligned}
$$
Use $T$ and the rest of the 49-coordinate formula for $Z$
from JOINT-PLANE-56 (1) in these bases. The new $H$ is an
unrestricted effective representative modulo the current
third space. Indeed $L,\ xX^6-yX^3$ project to an invertible
pair on slots 6 and 3. Denote the three high parts of $Z$
by $g_K,g_b,g_a$, and write $l=Z_3-t Z_4$.

For $y>0$ this is a genuine history 54 calculation on the
guard
$$
                        2x/y+2tz_1+t^3-z_2\ne0 .                   \tag{1}
$$
Use the ordinary third pivot $C=D+(x/y)X^3$ and the construction
of JOINT-PLANE-56 §2. Even if (1) vanishes take small variations
of $z_2$. This gives membership in the same-degree closure
without needing an explicit bound on any input coefficients.

The two additional readouts are on $Q,L$. For $y>0$ use
$v/y$ on $L$, and solve $A$ on $Q$. All remaining equations
are precisely
$$
 \begin{aligned}
   \mathcal F_{K,a,b}
      &=(g_K-K,\ g_b-2tv-b,\ g_a+v-a)=0,\\
   \mathcal G_{A,B}
      &=y(B-tA-l)-xv=0 .                                         \tag{2}
 \end{aligned}
$$
On the two end faces the high map is the same after a diagonal
coordinate change $S$. It changes the signs of
$$
                 z_3,z_5,z_{12},z_{16},z_{21},z_{26},z_{34},z_{42}.
$$
The first sign compensates the changed basis in $H$, and
the others compensate the seven occurrences of the $L$
coefficient in $T,M,R,N,K_{\rm polar},F,G$.
In particular $\det S=+1$. The coordinate $v$ does not flip.
The last equation, in contrast, has values $-v$ and $v$
on the two faces. This sign together with $\det S=+1$
is essential for the integer winding below.

## 2. The global test

Take a bounded region in $(z,\theta)$, including its ends
at $\theta=0,\pi$, with compact closure in $z_{30}>0$.
Its first end section is a bounded open set $U$ in $z$,
and its last is $S U$. Use a piecewise smooth boundary
with ordinary product collars at the ends. Assume
$$
            g_K(z,\theta)\ne K
                      \quad\text{on the whole lateral boundary}.   \tag{3}
$$
The condition includes the boundaries of the end sections.
Only 48 coefficients are involved in this exclusion. No
condition on the other coefficients or on intermediate
projected critical points is used.

**Theorem.** At this $K$, the joint closure of history 54
alone contains every $(A,B)$ at each $(a,b)$ on the projected
central curves or in any region where their total winding
number is nonzero. Use the curves of $f_K^{-1}(K)$ in $U$.
For the winding statement initially take $K$ regular on those
curves. More generally the sufficient test off the projected
curves is exactly the nonvanishing of the single Brouwer degree
$$
       I=\deg\big((f_K-K,\ f_b-b),\
                          U\cap\{f_a>a\},\ 0\big).                 \tag{4}
$$
No actual pole count occurs in (4). One may replace $f_b-b$
there by $f_b-b+2t(f_a-a)$, by a straight homotopy. The
zero set cannot meet the added cut $f_a=a$ off the central
curves, and the other part of the boundary is excluded by
(3). Thus even the varying tilt of the projected 54 equation
has disappeared from the winding test.

**Proof.** A point on a central curve means $f(z)=(K,b,a)$
for some $z\in U$. At $y=0$ use the arbitrary finite low
readouts directly and pass to limits from $y>0$. This gives
every $(A,B)$.

Otherwise append to the domain a free $v$ interval $(-M,M)$,
chosen large enough to contain every possible $a-g_a$
on its closure. Use the combined map $(\mathcal F,\mathcal G)$
in (2). On all faces other than the two semicircle ends
the first 50 entries cannot vanish. On the end faces
$\mathcal F=0$ implies $v\ne0$ by the exclusion of a central
match. Thus the full map is nonzero on the boundary for
**all** $A,B$.

On the initial face, let $d_+$ and $d_-$ be the degrees of
$\mathcal F$ at zero in $v>0$ and $v<0$, respectively, with
the common coordinate order $(z,v)$. On the last face these
degrees are unchanged since $S$ preserves orientation.
At the negative last-coordinate pole of the normalized
full boundary map the contributing parts are $v>0$ at the
first face and $v<0$ at the last. The two faces have opposite
orientations. Consequently the boundary degree is, up to a
single sign,
$$
                               d_+-d_- .                           \tag{5}
$$
This computation does not require that all the boundary
zeros of the 50 entries be simple. One may perturb those
entries by a common small regular value on the end faces,
retaining their correspondence and keeping the entire
boundary zero-free for the full system. Equivalently use
local degree on the two open faces.

Eliminate $v=a-f_a(z)$ with its positive unit pivot.
The reduced equations on both faces are
$(f_K-K,\ f_b-b+2t(f_a-a))$. The cut $v<0$ gives exactly
(4) by the homotopy there, so $d_-=I$. The sum of the
two degrees is zero since on all of $U$ the last reduced
entry can be deformed to the constant one by (3).
Thus $d_+-d_-=-2I$. In particular a nonzero winding doubles
instead of cancelling between the two ends. The same computation modulo two loses this integer test.
A nonzero degree forces a simultaneous solution in the
interior and proves the theorem. If (1) holds at the
solutions they give actual programs.

For regular $K$, the equality with the total winding follows
by restricting to the oriented compact $f_K$ level. On a
regular positive horizontal ray based at $(a,b)$ each
crossing contributes the sign of the derivative of $f_b$
along that level. This is the degree in (4) because the
48 entries of $f_K$ come first. A small perturbation gives
the same statement for any missing center of the loops.
In particular one isolated Jordan curve, traversed once
on that level, suffices to cover its whole enclosed region
times the entire low plane. No local curvature or tangent
condition is needed. The nonzero degree and the high
boundary exclusion persist near the fixed data.

## 3. The escape alternative

One may form the parameter space of $(z,\theta)$ identifying
the two end faces by $S$, keeping $z_{30}>0$. The high block
$g_K$ descends to this space. Its real level is semialgebraic
in the semicircle coordinates. A compact union of connected
components can be isolated from the others by a bounded
neighborhood missing the level on its boundary. For instance,
use compactness, closedness of the level in the open parameter
space and finiteness of the components. An isolating
neighborhood with a piecewise smooth boundary transverse
to the cutting face may be used. After cutting it has the
two corresponding sections in §2. Equivalently choose small
product collars about the compact level on the cutting face,
then a finite union of coordinate boxes around the rest.

Consequently if a whole low-plane coverage test fails at
$(K,a,b)$, the sum of the central windings has to vanish
**separately on every compact high-level component**.
A central loop of nonzero winding must either be joined to
compensating loops or be joined by the actual projected
level to $z_{30}\to0$ or unbounded parameters. This is a
necessary global escape or cancellation, not merely failure
of one particular local continuation. The noncompact case
follows by semialgebraic curve selection outside compact
exhaustions. The cutting at an infinite coefficient of the
third pivot itself creates no additional untested boundary.

The qualification about compensating loops matters. The
exchange symmetries of the polar chart may reverse a sheet
orientation. For example the involution
$(N,K_{\rm polar})\mapsto
(\sqrt{z_{30}}K_{\rm polar},N/\sqrt{z_{30}})$ on the two
five-vectors reverses orientation and leaves the output
unchanged. Summing a whole invariant domain without checking
this cancellation need not produce a nonzero degree. For
regular general $K$ this involution cannot fix a single
central circle setwise. It would reverse its orientation
and therefore have a fixed point, whereas the fixed locus has
codimension five in the 49-dimensional central parameters.
It can still interchange different central circles in a
single component of the two-dimensional high level.

## 4. A less restrictive test for one high block

For fixed $(K,a,b)$ one need not impose (3). It suffices
that no lateral point have
$$
              g_K=K,\qquad g_b-b+2t(g_a-a)=0 .
$$
Assume that condition also at the end boundaries. The
same proof gives (5) without the assertion that the sum
$d_++d_-$ must vanish or that the shear may be removed.
Equivalently use the difference of the two corresponding
49-dimensional degrees on the cuts $f_a<a$ and $f_a>a$.
The stronger version in §2 is useful when an entire family
of low blocks is sought with one control of the 48 high
coefficients.

These results give sufficient conditions for genuine global
coverage in closure. They do not assert compact isolation
or nonzero winding for every high block.

## 5. An alternative with no isolating boundary, using only univariate staircases

There is a separate condition for a general fixed full high
block $(K,a,b)$. It avoids identifying which end meets
which other end along the real curves. Its cost is that
one must control the aggregate events at infinity. Unlike
(3) it needs no exclusions on other faces.

Use any real normalized circle of an actual ordered tilted
program curve at this high block. One may take histories
54 and 48 of [HORIZONTAL-SWITCHES](HORIZONTAL-SWITCHES.md), 56 and 57 of
[TILT-WINDING-56](TILT-WINDING-56.md), or any other such family. Use raw real
parameters with the square roots of positive spacings
adjoined as signed real parameters before normalization.
Keep the full real circles, rather than just one sign
of a square root. The rational line data $t,c$ are
generically finite and $t$ is nonconstant on each
contributing curve by [QUARTIC-MONODROMY](QUARTIC-MONODROMY.md). Only actual
curves on which every finite nonsingular parameter away
from finitely many exceptions supplies genuine data are
used. In particular at any remaining real point all
lines available as limits are legal for the closed image.

Give one circle an orientation. Cut at all zeros and poles
of $t$ and poles of $c$. Consider the arcs where $t>0$.
For a point missed by the tilted union the sign of
$B-tA-c$ is constant on every such arc. At each cut take
the indicator of positive sign on the outgoing side minus
the corresponding indicator on the incoming side, counting
a side only if $t>0$ there. The sum must be zero. More
explicitly, define the following three lists of signed counts.

* At $t=0$ with $c$ finite retain only odd-order zeros.
  Let $\sigma_p$ be the outgoing sign of $t$. Form
  $H_\Gamma(B)=\sum_p\sigma_p{\bf1}_{B>c(p)}$.
* At a pole of $t$ with $c/t$ finite retain only odd-order
  poles. Write $a_p=-\lim c/t$. With the same outgoing
  sign convention form
  $V_\Gamma(A)=\sum_p\sigma_p{\bf1}_{A<a_p}$.
* At all remaining cuts, $|c|\to\infty$ and $t/c\to0$.
  Take
  $P_\Gamma=\sum_p({\bf1}_{t>0,\ c\to-\infty,\ {\rm out}}
        -{\bf1}_{t>0,\ c\to-\infty,\ {\rm in}})$,
  the indicators referring to their respective sides.

Every missing point satisfies
$$
                   H_\Gamma(B)+V_\Gamma(A)+P_\Gamma=0 .            \tag{6}
$$
At equality with any threshold the horizontal or vertical
limiting line already supplies the point. At an even-order
zero or pole of the first two types the one-sided
contributions cancel. This proves the rule, including
escapes of the earlier parameters. It uses no pairing of
the cut points. One can reduce (6) modulo two to forget
all orientation choices. One can also reverse the sign
of the tested slope sector and use the other arcs.

Stack (6) as a vector over any list of these circles.
If $-H(B)-P$ is outside the finite list of vectors
$V(A)$, every $A$ is covered at this $B$. Only the sorted
thresholds in each separate coordinate are needed. One
can further restrict $A$ to the range
$$
            |A|\le\min_j\big(|B-b_j|/\epsilon_j-1\big)
$$
using any verified collection of the horizontal switches
with heights $b_j$ and band constants $\epsilon_j$.
Likewise remove all the vertical strips of [VERTICAL-FIRST](VERTICAL-FIRST.md)
from the test of $V(A)$. These restrictions follow directly
from actual or closed real attainability and do not require
an orientation convention on the switches. A horizontal
switch line shared by two sectors can instead be cancelled
from their signed sums by taking opposite weights when
their outgoing orientations agree.

At a simple pole of POLE-FOLD-54 with $t>0$, $v\ne0$,
the contribution to $P_\Gamma$ is
$-\operatorname{sgn}(v)\operatorname{sgn}(dq/ds)$ in the
oriented coordinate $s$, since $c=l+v/q$. Thus the
projected degree in §§1–2 computes the aggregate of
these terms on an isolated family. Other poles cannot
simply be discarded in (6).
