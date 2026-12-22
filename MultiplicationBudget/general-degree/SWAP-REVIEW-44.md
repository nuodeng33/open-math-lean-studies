# Swapping the two horizontal directions on the quartic wall

Use the centered monic degree-44 expansion of
[QUARTIC-WALL-44](QUARTIC-WALL-44.md) with $t=X^4+aX^2+bX+c$.
Let $y=|\Delta|$, $\beta=|b|$, $\Delta=C_0$ and let $r$ denote a
small ball radius. We work first with $y\beta>0$.

**Claim.** Consider a point of $\Delta=0$ with $C_1=C_2=0$.
If $A_9\ne0$, a neighborhood has regular seven-product solutions
off $\Delta=0$ when $b$ is nonzero at the center. If $A_9=0$
and $A_8\ne0$, the fraction outside the regular image in a ball
about the point is $O(r^{2/3})$ when $b$ is nonzero at the center.
At centers with $b=0$ the respective bounds are $O(r)$ and
$O(r^{1/3})$. The argument uses only the signed $B_9$ and $B_8$
inverses of [QUARTIC-WALL-44](QUARTIC-WALL-44.md) and
[QUARTIC-STRATA-44](QUARTIC-STRATA-44.md). The estimates leave
the other coefficients free. In the $A_9$ case $C_2=0$ can also
be dropped.

## 1. The exact change of basis

For $N>0$ put
$$
  \tau^3=-\Delta/(4b),\quad f=\tau N^{-2/3},\quad
  Z=t/N,\quad U=fX^2,\quad V=-bf^2X,\quad W=UV .
$$
Then
$$
  U^2=V+\mu Z+\alpha U+\chi,\qquad V^2=\nu U,\qquad
  (\mu,\alpha,\chi,\nu)=(f^2N,-af,-cf^2,b^2f^3).
$$
Also $WU=V^2+\mu ZV+\alpha W+\chi V$, $WV=\nu U^2$ and
$W^2=\nu(W+\mu ZU+\alpha U^2+\chi U)$. Hence the full slot
multiplication table tends to that of $U^4=0$, $V=U^2$, $W=U^3$
as the four parameters tend to zero. In the actual basis the
coefficients of $Y/N^{11}$ are
$$
   \frac{P_i}{N^{11-i}},\quad
   \frac{B_i}{\tau N^{11-i-2/3}},\quad
   -\frac{A_i}{b\tau^2 N^{11-i-4/3}},\quad
   \frac{4C_j}{\Delta N^j}
$$
in the constant, $U,V,W$ layers respectively, omitting the four
free slots. The terms $Z^{11}+4WZ^9$ are fixed.

Take $p=2$ or $3$ and $A=A_{11-p}\ne0$. The choice
$$
 N=\left(\frac{16|A|^3}{\beta y^2}\right)^{1/(3p-4)}
$$
makes the retained $VZ^{11-p}$ coefficient exactly
$-\operatorname{sgn}(A b)$. Both signs have certificates.
Explicitly $N=4|A_9|^{3/2}/(\beta^{1/2}y)$ or
$N=4^{2/5}|A_8|^{3/5}/(\beta^{1/5}y^{2/5})$.

## 2. Quantifiers and volume

If $A_9$ is nonzero at the center, then $|f|=y/(4|A_9|)$ and
$\mu=y/(4\sqrt{\beta |A_9|})$. On any sequence to the center
with $\beta/y^2\to\infty$, the four table parameters tend to zero.
The $A_i$ entries with $i<9$ are $O(N^{-1})$ or smaller.
The $U$ entries are $O(\beta y)$ or smaller. The $C_1$ entry is
$O(|C_1|\sqrt\beta)$ and the higher ones are $O(\beta y)$ or
smaller. Only the desired sign remains. A regular inverse persists,
so a nearby miss with $y\beta>0$ requires $\beta\lesssim y^2$.
This is impossible near a center with $b\ne0$ and restricts one
coordinate to width $O(r^2)$ at a center with $b=0$.
In fact when $b=0$ at the center, $Y_{37}=A_9\ne0$ there. The
independent [four-odd-row test](SEVEN-FOUR.md) gives a whole
neighborhood in the closure, with exact programs off $Y_{41}=0$.

For $A_8\ne0$, $A_9=0$ at the center, one has
$$
 |f|=\frac{y^{3/5}}{4^{3/5}\beta^{1/5}|A_8|^{2/5}},\qquad
 \mu=\frac{y^{4/5}}{4^{4/5}\beta^{3/5}|A_8|^{1/5}} .
$$
Take a sequence of misses on which both
$\beta/r^{4/3}\to\infty$ and $y/r^{5/3}\to\infty$.
Since $y=O(r)$, all four table parameters tend to zero.
The entry from $A_9$ is $O(rN)=O(r^{1/15})$. Lower $A_i$
give $O(N^{-1})$ or smaller. The $U$ entries are
$O(\beta^{3/5}y^{1/5})$ or smaller. The entries from $C_1,C_2$
are bounded respectively by constants times
$r\beta^{1/5} y^{-3/5}$ and $r\beta^{2/5} y^{-1/5}$, both tending
to zero. Those from $C_j$, $j\ge3$, are $O(y^{1/5})$ or smaller,
and the pure lower entries tend to zero. After taking a subsequence
the sign is fixed. A regular inverse persists, a contradiction.
Consequently each failure sufficiently near this center lies in
the union
$$
             \{\beta\le K r^{4/3}\}\ \cup\ \{y\le K r^{5/3}\}
$$
for a fixed $K$. Divergence of the two ratios in the contradiction
is important. A fixed unit multiple at the two cutoffs alone would
not imply convergence to the limiting table.

A sharper necessary condition, by the same argument, is the union
$$
 \beta\lesssim y^{4/3}
 \quad\text{or}\quad
 y\lesssim r^{5/2}\beta^{-1/2}
                +r^{5/3}\beta^{1/3}+r^5\beta^2 .                   \tag{1}
$$
These three terms come respectively from $A_9,C_1,C_2$.
When $b=0$ at the center the second region in (1) has relative
volume $O(r)$, by integrating in $0<\beta\lesssim r$.
The first has relative volume $O(r^{1/3})$. Moreover a point
lacking an exact program must satisfy $\beta\gtrsim y^{4/3}$
by [SEVEN-FOUR](SEVEN-FOUR.md) on bounded sets.
Thus only a comparable band of $\beta$ and $y^{4/3}$ matters
in the first region for actual gaps.
All these volume calculations use the independent smooth coordinates
$b,\Delta$. The two zero hyperplanes are null.

## 3. Physical recovery and rank

The physical degrees in each slot block are $4i,4i+2,4i+1,4i+3$.
For fixed finite data this change is triangular with nonzero diagonal
after permuting the middle two entries. In the 39-row chart of
[QUARTIC-DIRECTIONS-44](QUARTIC-DIRECTIONS-44.md) use the independent
basis elements $U,V,W$ everywhere in place of the limiting
$U,U^2,U^3$. The first two products supply
$E=\langle1,U,V,Z\rangle$. Since $U^2,V^2\in E$ and $UV=W$,
the same third product works. For product four write
$J=Z+p_0U+q_0V$ with $p_0=h-k,q_0=i-n$ in that chart.
Then $T-HJ$ belongs to $\langle E,H,ZU,ZV,W\rangle$ by the
displayed multiplication identities. The three correction columns
$ZJ,UJ,VJ$ modulo $E,H$ are
$$
 (p_0-k,q_0-n,-g),\quad (1,0,q_0),\quad(0,1,p_0).
$$
Their determinant is the original $-b_*$. Products five and six
still split by the two strict positive discriminants and the
positions are distinct. Product seven still gives a monic output
in the slot basis, with next slot zero. The Jacobian in the
39 active slots is unchanged at the limiting table. At each finite
step the actual coefficient differential is obtained using an
invertible output transformation. It retains rank 39 before
restoring the four independent readouts.

For the alternative 36-row chart of
[QUARTIC-POWERS-67](QUARTIC-POWERS-67.md), put
$$
 H=Z^2+hZV+vZU+wW,\qquad L=Z+dV+eU .
$$
In its prescribed $T$ use $V,U,W$ for the second, first and third
layers. Write $B_0=-ve\mu$ and
$$
 b'=b_1-ve-we\mu-B_0h,\quad
 j'=j_1-hd\nu-ve\alpha-B_0v,\quad k'=k_0-we\alpha-B_0 w.
$$
Then $T-HL\equiv B_0H+b'ZV+j'ZU+k'W\bmod E$.
Put $g=w-he-vd+2de$ and $z=(eb'+dj'-k')/g$.
The fourth product
$$
 \big(H+zZ+(b'+(h-d)z)V+(j'+(v-e)z)U\big)L
       \equiv T+(z-B_0)H\pmod E .
$$
For product three use the formula from the same paper replacing
the occurrence of $U^2$ in each factor by $V$.
The actual top slots at physical drops two, three and five are
$4v+3e,\ 4h+3d,\ (4v+3e)(4h+3d)+4(w-hv)-3de$.
The first two exchange positions. In particular their Jacobian
in the prescribed three top coordinates is a permutation matrix.
No contribution at drop five arises from a drop-four carry,
since that carry preserves degree or loses at least two.
The other 36 active rows are exchanged within their degree blocks.
In both charts the upper normalization and the final scaling of
the fixed-basis output are invertible. No uniform lower bound on
the physical change-of-basis determinant is needed.

For a separate exact check use [swap_review44.py](swap_review44.py)
with python-flint and assertions enabled. The 160 rational cases
reconstruct the two gates, both end charts, the signed normalization
and the exchange of the two upper slots. The algebraic identities
above give the general argument.
