# A degree at the infinite position on the logarithmic curve

Use the real oriented curve $\mathcal C$ of
[LOG-CONE-44](LOG-CONE-44.md), both coefficient pairs
$p,q$ of [LOG-MARK-44](LOG-MARK-44.md), and $\mathcal T$,
$\mathfrak l$ of [LOG-PAIR-44](LOG-PAIR-44.md).
We use the complete fixed general real target $Y$.
The scalar in this calculation detects the limiting position
going to infinity. The count by level, including the finite
positions on the same curve, is in [LOG-END-FLUX](LOG-END-FLUX.md).

## 1. A degree on the original curve before the first mark

Now consider all points of $\mathcal C$, independently of whether
they were limiting markings. Use $q=(i,j)$ and $q_3=Di+Uj$
from LOG-MARK-44 §1 and $k=(U,D)$. Define a scalar on triples
by
$$
 \begin{split}
 \mathcal B(A,B,C)&=\det(k,q)(C+(u-d)B+(v-e)A)\\
                  &\qquad-h\det((A,B),q)+q_3\det((A,B),k).
 \end{split}
$$
The following is polynomial on the open curve $h\ne0$ and has
no denominator at $a_0=0$:
$$
      \mathcal D_0=\mathcal B\left(
               \mathcal T(2h a_0 WS-2\Phi W H^3/S)\right).          \tag{1}
$$
Where ordinary this is $h a_0\det(k,q)\mathfrak l$.
Let $N_\sigma$ be the number of real intersections $h=R_0=0$
where $\mathrm{sgn}(-R_1)=\sigma$.

**Degree formula.** On the part of $\mathcal C$ of sign
$\mathrm{sgn}(h)=\sigma$, the function $\mathcal D_0$ is proper
and has degree
$$
                              1-N_\sigma.                           \tag{2}
$$
For this count use general high data as in LOG-CONE-44.
No actual target roots are needed for the orientation calculation.

At the unbounded quartic ends of LOG-CONE-44 §2, the degree
under the scaled dilation of (1) is 55. The signs of its leading
terms at $\sigma=1$ are $-,+,+,+$ on the four ordered universal
directions. See [low_degree.py](low_degree.py) and its
[replay](low-degree-replay.txt) for
strict algebraic enclosures by the same methods as LOG-MARK-44.
At $\sigma=-1$ all four signs reverse by reflection.
Using the orientation $-\sigma\cdot(+,-,+,-)$ on outgoing ends
from LOG-CONE-44 gives total contribution $+1$ at either sign.

We give the other end contributions explicitly. Use the notation
$r=\eta/c$, $\Delta,V_*,v_*$ of LOG-MARK-44 §4, taking their
limiting values at $h=R_0=0$. Set $R=WH^3/S$ in this paragraph.
As $|c|\to\infty$, put $T_2=3/8-9r/2+3r^2$. The needed terms are
$$
 \begin{aligned}
 (R_{-2},R_{-3})/c^2&\longrightarrow T_2 k,\\
 (R_{-5}+(u-d)R_{-3}+(v-e)R_{-2})/c^2
             &\longrightarrow 2UD T_2,\\
 \det((R_{-2},R_{-3}),k)/c&\longrightarrow 3\Delta/2.
 \end{aligned}
$$
In the last expression use the varying $k$. Indeed
$R=(1+c/L)^{3/2}H^3/Z^2$ and $H=[Z]_{>0}-rc\psi$.
Terms cubic in $c$ start at degree $-4$ and miss $-5$.
For the quadratic terms, the needed drops of the normalized
order-zero coefficient are $2,3,5$. At $h=0$, replacing $\psi$
by $[Z]_{>0}/L$ leaves all three unchanged. The coefficient then
agrees there with $T_2 Z/L^2$. The first two entries agree even
before the limit since $h$ affects only the fifth drop. In the
linear coefficient at slots $-2,-3$ the only effective term is
$3Z/(2L)$, since $[Z]_{>0}/Z$ differs from one first at drop eight.
This proves the three displays using
$\Delta=D[Z/L]_{-2}-U[Z/L]_{-3}$.
The powers higher than three cannot enter.

Now $q/c^3\to V_* k$ and $\det(q,k)/c^2\to v_*\Delta$.
Thus
$$
     \mathcal B(\mathcal T(R))/c^4\to
                 2UD\Delta(3V_*/2-v_*T_2).
$$
The parenthesis is strictly negative because $V_*<0$,
$v_*,T_2>0$ by $-0.269<r<-0.268$ in the limit.
For the other term of (1), $h a_0=O(1/c)$ and each entry of
$\mathcal T(WS)$ has size $O(c^6)$ by the missing next slot
at the highest possible order. It therefore contributes only
$O(c^8)$. Finally
$\Phi/c^5\to2\binom{1/2}5 UD$.
Consequently $\mathcal D_0/c^9$ has nonzero limiting sign
$\mathrm{sgn}(\Delta)$. Exactly one of the two ends at this
finite quartic tends to positive infinity. The orientation
calculation of LOG-CONE-44 §3 gives its contribution as
$-\mathrm{sgn}(J_0\Delta)=-1$, since $J_0=21\Delta/16$.
Both ends have sign of $h$ equal to $\mathrm{sgn}(-R_1)$.
This proves properness and (2).

## 2. The generic position guards

We first verify the generic guards at the zeros in §1.
The ambient curve over the upper data is smooth and irreducible
by its two independent eliminations. On $h a_0\det(k,q)\ne0$,
equation (1) solves for $Y_{15}$ independently of these
eliminations. The upper rows $Y_{18},Y_{17}$ can prescribe the
other two Laurent coordinates freely. This yields the two
nonzero tests for the second position from LOG-PAIR-44 (8), namely nonzero $\alpha$ and
$r_3+\alpha q_3/h$ on the plane.
A zero at $\Phi=0$ is excluded by the separate $Y_{19}$ slope.
A zero at $\det(k,q)=0$ is likewise excluded generically: for
$q=b'k$ the functional $\mathcal B$ on the first two entries
is $b'(2UD-h)\det((A,B),k)$, still generically nonzero.
At $a_0=0$ one has $n=c$. Expanding $W H^3/S$ from
$S=H^2(L+n)+H(tL+xX^2+yX)+O(8)$ gives the first two entries
of its triple $-x,-y$ and the third $ex+dy$, since all higher
corrections miss the needed slots. Inserting these into
$\mathcal B$ gives
$$
              \mathcal B(\mathcal T(W H^3/S))
                              =(h-2UD)\det(p,q).
$$
Again this is nonzero generically on the indicated divisor.
The free $p,q$ entries and the structural parameters are those
of LOG-MARK-44 §2. Thus all omitted loci have insufficient
dimension to affect a general target. The same argument
using generic smoothness proves regularity at every ordinary
zero over a general target.
