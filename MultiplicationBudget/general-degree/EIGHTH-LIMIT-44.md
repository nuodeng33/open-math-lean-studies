# A real nonexistence test at the eighth power in the common-TH limit

Use the chart and notation of
[NINTH-44-OBSTRUCTION](NINTH-44-OBSTRUCTION.md), still with any
fixed real table $U^4=\mu Z+A U^2+B U+C$. That note rules out
regular limiting inverses through degree eight. Here we impose
the full limiting equations at degree eight, allowing singular
solutions,
$$
  K_{38}=K_{37}=K_{35}=0,\qquad
  FG+r_0T+s_0H= Z^8+zU^3 \pmod{\langle1,U,U^2,Z\rangle},
  \qquad z\ne0 .                                                 \tag{1}
$$
In this note $F=F^0$ since the leading scalar is zero, and $m\ne0$.

**Necessary conditions.** Every real solution of (1) satisfies
$$
                  B=0,\qquad v=0,\qquad h\delta l\ne0,\qquad
                  l_1=l_2=l,\qquad \delta=d_1-d_2 .
$$
In particular **no real solution at all** exists for $B\ne0$.
In the normalization by the size of a fixed nonzero quartic
coefficient triple, this includes all quartics with nonzero
linear coefficient after centering.

Thus a sequence approaching these limiting right sides and
parameters with $B\ne0$ cannot have bounded chart coordinates
with $m$ bounded away from zero. Otherwise it admits a subsequence
converging to a solution of (1), by continuity of the divided
rows. This conclusion concerns the specified normalization and
chart. It gives no excluded set of physical degree-44 targets.

## 1. The shared right factor

From the triangular equations of the preceding note,
$$
 R_1-R_2=-\delta(Z+7h U^2/3+7vU/3),\qquad \delta hv=0 .           \tag{2}
$$
Suppose $\delta=0$, so the common right factor is
$Q_0=H+rZ+uU^2+lU$. Then
$$
 F=(a Z+x U^2+y U)Q_0+(1-a)T+fH+E,\qquad
 G=(T+dH+e Z+pU^2+qU)Q_0+gT+g'H+E',
$$
with $E,E'$ in the free readout. The coefficient $1-a$ follows
from slot 32. Slots 30 and 29 require
$$
            x=-(1+4a)h/3,\qquad y=-(1+4a)v/3 .
$$
Substituting in slot 27 gives $Y_{27}=-5hv/9$, so $hv=0$.

The next calculation works for either of these choices.

| case | $w$ | $s$ | $\beta$ | slot $i$ | coefficient $b_*$ |
|---|---:|---:|---:|---:|---:|
| $h=0$, $v\ne0$ | $v$ | $u$ | $1$ | $26$ | $b_1$ |
| $v=0$, $h\ne0$ | $h$ | $l$ | $B$ | $25$ | $j_1$ |

The two corresponding divided equations from the preceding note
give $b_*=2\beta w^2/9-s/3$ and $k=4sw/9-14\beta w^3/81$.
The residuals are
$$
 9Y_i=(12a+3)s-(14a+6)\beta w^2,\qquad
 81Y_{23}=-w\big((72a+63)s+(70a+10)\beta w^2\big).
$$
The resultant of $Y_i,Y_{23}$ in $s$ equals
$$
          -4\beta w^3(154a^2+137a+34)/243 .
$$
The quadratic has discriminant $-2175$. Thus only the second
case with $B=0$ can survive over the reals. The two linear
coefficients of $s$ never vanish together, hence this remaining
case requires $l=0$.

For $\delta\ne0$ and $(h,v)\ne(0,0)$ the calculation of slot 27
in the preceding note already forces $v=0$, $h\ne0$, $B=0$.
It remains to eliminate $h=v=0$ and then the option $l=0$.

## 2. Both leading prefix entries zero

Put $h=v=0$. By (2) the two right factors share
$L=uU^2+lU$. The three divided equations force
$b_1=-u/3$, $j_1=-l/3$, $k=0$. Thus
$$
 H=Z^2,\quad T=Z^3-LZ/3,\qquad
 V_i=\big(Z^3+d_i Z^2+(e_i-L/3)Z+M_i\big)(Z^2+r_iZ+L)
$$
where $M_i=p_iU^2+q_iU$. Slots 30 and 29 give $F_{10}=F_9=0$,
so the coefficient of $Z^2$ in $V_1-V_2$ gives
$M_1-M_2=-4\delta L/3$.

Let $\overline M=tM_1+(1-t)M_2$ with the usual mixing parameter.
After matching slots 32, 26, 25 and 23, the factors have the form
$$
 \begin{aligned}
 F&=Z^3+fZ^2+(g-2L/3)Z+\phi,\\
 G&=Z^5+sZ^4+(t_0+2L/3)Z^3+(g_2+M)Z^2\\
  &\quad +(g_1+N-L^2/3)Z+\overline M L+\psi .
 \end{aligned}
$$
Here $\phi,\psi\in\langle1,U,U^2\rangle$,
$M=\overline M+cL$, $N\in\langle \overline M,L\rangle$.
Indeed each $M_i$ lies in that span, and these formulas follow
from the displayed products, with $U^4$ in the constant block
of $F$ reduced using the table. Slot 23 kills the remaining
cubic of that block. We have kept $L^2$ and $\overline M L$
unreduced in $G$.

The mixed coefficients of $Z^5$ require
$\phi=\phi_0-M-2(f-s)L/3$. The cubic coefficient of $Z^4$
is $-14ul/9$, so $ul=0$. Then the cubic coefficient of $Z^3$
is $-[U^3]\big(\overline M L\big)/3$ and must vanish.

* If $L\ne0$, it is a multiple of either $U$ or $U^2$, and the
  last equality makes $\overline M$ a multiple of $L$. For
  $L=lU$ the $U^2$ coefficient of $Z^4$ is $-7l^2/9$, a
  contradiction. For $L=uU^2$ the $U$ coefficient of $Z^4$ is
  $-7Bu^2/9$. This forces $B=0$. All terms are then even in $U$
  except possibly the linear term in $\psi$, which slot 13
  forces to zero. Thus $z=0$, impossible.
* If $L=0$, then $M=\overline M$, $N$ is proportional to $M$,
  and $\phi\in\langle1,M\rangle$. The two mixed coefficients in
  $Z^3$ imply $\psi\in\langle1,M\rangle$. Slot 11 gives
  $[U^3]M^2=0$. The only possible cubic in the constant block is
  from $\phi\psi$, so again $z=0$.

All these mixed coefficient identities include the reductions
from $\mu Z$, even when the table has a nonzero $Z$ term.

## 3. The remaining parity condition

We are left with $v=B=0$, $h\ne0$ and $l_1=l_2=l$. Suppose
$l=0$. The divided equations give $j_1=k=0$. Now the prefix
and both right factors are even in $U$. From $F_9=0$ the two
left factors have the same coefficient $q$ on $U$. Their
contribution to the odd part of $F$ is
$-m\delta q\,U(Z+7hU^2/3)$, in addition to the linear readout.
Slot 25 therefore forces $\delta q=0$, and the odd part of $F$
is just $f_1 U$. The odd part of $G$ is
$qU(H+\bar r Z+\bar u U^2)+g_1 U$. As $F_{10}=-2h/3$ and
$G_{18}=2h/3$, slot 21 gives $f_1=-q$ and slot 19 gives
$-qh/3=0$. Thus $q=f_1=0$. Slot 13 then forces $g_1=0$,
which precludes a nonzero cubic. Hence $l\ne0$. Section 1
now excludes $\delta=0$ as well.

The [exact check](eighth_limit44.py) verifies the shared-factor
resultant, the mixed coefficients of §2 and the final odd rows using the symbolic
table of [ninth44_obstruction.py](ninth44_obstruction.py).
Run `python -B eighth_limit44.py` with SymPy and assertions enabled.
See the [replay](eighth-limit44-replay.txt).
