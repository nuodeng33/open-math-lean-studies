# The zero difference coefficient at the eighth-power limit

There is one qualification in the compactness statement of
[EIGHTH-LIMIT-44](EIGHTH-LIMIT-44.md). There $m$ was assumed
bounded away from zero. The following argument permits $m\to0$
when the normalized second output factor remains bounded.
It uses no formula for its lower coefficients.

**Claim.** For $B\ne0$, take any physical sequence in the
normalization of [NINTH-44](NINTH-44.md) approaching the
eighth-power limiting rows of (1) in EIGHTH-LIMIT-44, with table
parameters converging, $\gamma\to0$ and $D_i\to0$ for $2\le i\le5$.
The 35 chart coordinates and the coefficients of $G$ cannot all
stay bounded. In particular the 35 coordinates cannot stay bounded
if $\gamma/m$ stays bounded, by (3) and (4) there.

Indeed pass to a subsequence on which all of these converge.
A nonzero limiting $m$ was excluded for $B\ne0$ in
EIGHTH-LIMIT-44. Suppose $m\to0$. The normalized $\xi$ stays
bounded because $T,G$ do. Thus $F$ tends to $E_F$ in
$\langle T,H,Z,U^2,U,1\rangle$.
The second factor $G$ still has $G-TH$ of slot degree at most
16 with slot 15 zero, since these properties hold identically
before the limit, even with $m$ arbitrarily small. The three
divided equations (5) also pass to the limit.

We rule out this latter possibility for **all** tables. Slot 32
gives $F=T+fH+E$. Slots 30 and 29 are $h/3$ and $v/3$, so
$h=v=0$. In particular $G_{18}=G_{17}=G_{15}=0$. Comparing
slots 26 and 25 with the divided rows at 38 and 37 gives
$$
       b_1+G_{14}=2b_1+G_{14}=0,\qquad
       j_1+G_{13}=2j_1+G_{13}=0 .
$$
Then slot 23 and the divided row at 35 give
$k+G_{11}=2k+G_{11}=0$. Thus $T=Z^3,H=Z^2$ and one can write
$$
 F=Z^3+fZ^2+gZ+\phi,\quad
 G=Z^5+sZ^4+t_0Z^3+MZ^2+NZ+P
$$
with $\deg_U\phi,\deg_U M\le2$ and $\deg_U N,\deg_U P\le3$.

The coefficient block at $Z^5$ gives $M\in\langle1,\phi\rangle$.
The block at $Z^4$ then gives $N\in\langle1,\phi\rangle$, and
$Z^3$ gives $P\in\langle1,\phi\rangle$. For the last step,
a reduction of $\phi M$ from $Z^2$ can contribute a scalar
from $U^4\mapsto\mu Z+\cdots$ in the $Z^3$ block. No higher
power of $U$ occurs there. The cubic coefficient in the $Z^2$
block gives $[U^3]\phi M=0$, so $[U^3]\phi^2=0$ because
$M=-\phi+\text{scalar}$. Consequently $[U^3]\phi P=0$,
contradicting $z\ne0$. This proves the claim.
