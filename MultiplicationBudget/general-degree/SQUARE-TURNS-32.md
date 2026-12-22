# Both turns and a quadratic shift in the square direction

Use [the square labels and miss convention](SQUARE-WINDOWS-32.md)
for six products. Suppose a tuple in the closure of the simultaneous
B and C misses satisfies
$$
             A=B=w=x=y=0,\qquad c>0,\qquad D\ge0 .
$$
Allow arbitrary $b,z$. Put $u=\sqrt{20/7}\,|b|/\sqrt c$ and
$r=D/c^2$. Then
$$
 \boxed{\displaystyle r\le\frac17-\frac1{14}\min\{u,1/7\}.}       \tag{1}
$$
The inequality is strict if $b\ne0$. In particular $r<2/9$ for
every such tuple. There is no assumption $c\ge b^2/6$.
There is also a necessary restriction on the size of $b$,
$$
     \frac{b^2}{c}\le 8+\frac{13}{4}s_0,\qquad
                  s_0=\frac{16\sqrt{41}-88}{43}.                 \tag{2}
$$
The same neighborhood and general-direction consequences as in §1
of SQUARE-WINDOWS-32 apply whenever a necessary inequality fails.

Normalize by scale $t=1/\sqrt c$ to $c=1$. Thus $D=r$ and
$b$ in the proof is the original $b/\sqrt c$. Simultaneously
reversing $b,d$ leaves $\Delta,\Phi,q^2$ unchanged by the formulas
below, so take $b\le0$. In the notation of
[QUARTIC-WINDOWS-32](QUARTIC-WINDOWS-32.md),
$$
        q^2=3d^2/4+bd-2,\qquad L=3d+2b .
$$
Let $d_+>0>d_-$ be the two zeros of $q^2$ and $s_\pm=d_\pm^2$.
Then $s_+\ge8/3$, $s_-\le8/3$, $s_+s_-=64/9$.
On either exterior ray including its turn we need
$\Delta\ge0$, $\Phi\le0$ by continuity. Neither test uses $z$.
At a turn put $s=d^2$ and substitute $b=(8-3d^2)/(4d)$. This gives
$$
 \begin{aligned}
 64s\Delta&=s^2(s-8)^2-16r(3s+8)(5s-8),\\
 -16s\Phi&=s^2(43s^2+176s-64)-16r(8-s)(3s+8).
 \end{aligned}                                                     \tag{3}
$$

**First range, $s_+\le20/7$.** Use the additional point
$d_0=\sqrt{20/7}$. Here $u=-bd_0$ and $q^2=1/7-u\ge0$.
At this point the B discriminant is
$$
 \begin{aligned}
 \Delta&=(1/7-r)(60/7+4u-7u^2/5)-uP(u)/4900,\\
 P(u)&=2401u^4-20923u^3+43120u^2-27020u+7200 .
 \end{aligned}
$$
On $0\le u\le1/7$ we have
$P(u)\ge7200-27020/7-20923/343>3200$.
The factor of $1/7-r$ is positive and at most $64/7$.
Thus $\Delta\ge0$ gives (1), strictly when $u>0$.

**Second range, $20/7\le s_+\le8$.** The positive turn in (3)
gives
$$
          r\le f(s_+),\qquad
 f(s)=\frac{s^2(s-8)^2}{16(3s+8)(5s-8)} .
$$
Its derivative is
$$
 \frac{s(s-8)(15s^3+24s^2-192s+512)}
      {8(3s+8)^2(5s-8)^2}.
$$
The cubic has positive coefficients in $s-20/7$, so
$r\le f(20/7)=2025/15631<13/98$.

**Third range, $s_+\ge8$.** Here $0<s_-\le8/9$. The negative turn
in (3) requires $43s_-^2+176s_- -64\ge0$ since $r\ge0$, and
$$
      r\le\frac{s_-^2(43s_-^2+176s_- -64)}{16(8-s_-)(3s_-+8)}
                 \le20/243<13/98 .
$$
Indeed the quadratic is increasing and the derivative of
$s^2/(16(8-s)(3s+8))$ equals $s(s+8)/((8-s)^2(3s+8)^2)>0$.
This proves (1).

Finally the sign of the same quadratic at $s_-$ is necessary
in all three ranges by (3), since $s_-\le8/3$. Its positive
root is $s_0$. The function $(8-3s)^2/(16s)$ decreases on
$(0,8/3]$, giving (2) at once from the negative turn.

Run `python -B square_turns32.py` with
[square_windows32.py](square_windows32.py) and
[quartic_windows32.py](quartic_windows32.py) alongside.
The [exact replay](square-turns32-replay.txt) uses Python 3.12,
SymPy 1.14 and python-flint 0.9. The source of the checks is
[square_turns32.py](square_turns32.py).
