# Terminal escape and the second sign of history 25

Use [MIXED-25](MIXED-25.md). In this note the two monic last
inputs have zero constants and the readout ranges over all of
$W$. Use monic 28 and 24 representatives $A,B$ with zero constants.
Write
$$
\begin{gathered}
 V=E+\langle H,T,P\rangle,\quad
 W=V+\langle A,B\rangle,\qquad E=\langle1,X,S=X^2,Q=X^4\rangle,\\
 N=I^2-J^2+w_*,\quad I=A+\alpha B+U,\quad
 J=qB+pP+tT+rH+e ,\quad U\in V^+,\quad e\in E^+,\quad w_*\in W .       \tag{1}
\end{gathered}
$$
Here $V^+,E^+$ use the nonconstant basis entries.
The relevant scale is $\Delta=q^2$.
The following estimates also allow a purely imaginary half-difference
on a real flag, or complex coefficients for the boundedness argument.

**Theorem.** Consider any convergent target sequence over convergent
old data (1), including the representatives and the coefficients
in the basis (2) of MIXED-25. Suppose at the limit
$$
 (f-d)h_L h_M\ne0,\qquad x' z'\ne0,\qquad 2w-uv\ne0 .               \tag{2}
$$
Here $x',z'$ are the coefficients of $B$ on $T^2,PH$ modulo $V$,
and $u,v,w$ belong to the octic $H$ as in MIXED-25. No assumption
on the 35-row inverse determinant is needed.

* The mean $I$ and $q,p,t,r$ stay bounded.
* Any unbounded sequence of the last inputs has a subsequence
  with $J=\lambda U_0+\lambda^{-1} Z$, $|\lambda|\to\infty$,
  $U_0=X$ or $X^2$, and $Z$ bounded in the degree-at-most-24
  part of $W$. In particular $q\to0$.
* For the target limit put $R=N-[\sqrt N]_+^2$. Such an escape
  implies
  $$
         (R_{27},R_{26})=(0,0)\quad\text{or}\quad
         (R_{27},R_{25})=(0,0).                                   \tag{3}
  $$
  Each alternative has codimension two in the full target space.

Thus unbounded last inputs over this regular part of the flags do
not produce a general codimension-one obstruction. This does not
exclude simultaneous escape of earlier registers, failure of (2),
or an ordinary critical point of the full image.

## 1. The upper bounds

Write $C=A+\alpha B$ and
$U=c_P P+c_T T+c_H H+Z_0$ with $Z_0\in E^+$.
The slots at 52 and 48 of (1) give bounds on $\alpha$ and $q^2$
by (7) of MIXED-25. On removing $C^2-q^2 B^2$ use the slots
44, 40, 38, 36 and 34 in turn. All quadratic terms in the lower
shifts have degree at most 32. Slot 44 bounds $c_P$.
The two columns $CT,BP$ begin at 40 and their difference has
nonzero row 38. Indeed it has leading part, up to sign,
$z'P(PH-T^2)$ there. The two columns $CH,BT$ begin at 36 and their
difference has leading part $x'T(PH-T^2)$ at 34. Since $PH-T^2$
has degree 22 with nonzero leading coefficient, this bounds
$c_T,qp,c_H,qt$.
In degrees above 28 the remaining terms give
$$
               2C Z_0=p^2P^2+2qr B H+O(1)\pmod{\Pi_{28}}.
$$
The bounds are coefficient bounds in any fixed norm.
Since $CM-P^2$ has degree at most 28, comparison at 32,30,29 gives
$$
               Z_0=\frac{p^2}{2}M+O(1+|qr|).                       \tag{4}
$$

Let $D_0=1+|p|^2+|q|\|e\|$. On the space $V^2$ use the uniformly
bounded coordinates of MIXED-25 (2), with $V,PT,P^2$ adjoined.
One can extend these coordinate functionals continuously to the
ambient space near the limiting flag. From (1) we have
$$
          (pP+tT+rH+e)^2 \in W+ Z_0^2 + O(D_0+|r|).                \tag{5}
$$
Indeed (4) bounds all contributions from $U^2-Z_0^2$ and
the mixed term $CU$ by the indicated quantity.
$Z_0^2$ belongs to $E^2$, which has zero components at the
coordinates $PT,T^2,PH,H^2,PE^+$ used next.

In (5) the $PT$ coordinate fixes the $A$ coefficient of the
unknown element of $W$ to $2pt+O(D_0+|r|)$. Its $B$ coefficient
is bounded by $O(D_0+|r|+|pt|+|pr|)$ by the $PH$ coordinate and
$z'\ne0$. Neither $Te$ nor $He$ produces an $H^2$ coordinate
when reduced using $TM=P-\rho HM-e_0 M$ and $HL=T$.
Consequently the $T^2,H^2$ components imply
$$
       |t|^2+|r|^2=O(D_0+|r|+|pt|+|pr|)=O(D_0)
$$
by absorption. The $PE^+$ coordinates now give
$$
                         |p|\,\|e\|=O(D_0).                       \tag{6}
$$
If $|p|$ diverges, boundedness of $q$ in (6) gives
$\|e\|=O(|p|)$, hence $t,r=O(|p|)$ and $Z_0/p^2\to M/2$.
Dividing (5) by $p^4$ forces $M^2\in W$ in the limit.
But its membership would imply $M^2=H+E$, forcing $h_M=0$.
This proves boundedness of $p$.

## 2. The only directions at infinity

Suppose $l=\|e\|\to\infty$, passing to a subsequence so $e/l\to e_*$.
Then $t,r,Z_0=O(\sqrt{1+|q|l})$. Dividing (5) by $l^2$ gives
$e_*^2\in W$, hence $e_*^2\in E+\mathbb C H$. If
$e_*=aQ+bS+cX$ with $a\ne0$, the three coefficients 6,5,3
force $2w=uv$, excluded. For $a=0$ one has $bc=0$. Thus
$e_*$ is a multiple of $X$ or $S$, in particular $e_4=o(l)$.

In fact $|q|l$ is bounded. To see this, compare the rows 28,26,25
in (1). In these three rows the terms involving $Z_0$ from $CU$
and the term $pt PT$ are $O(\sqrt{D_0})$. The other terms from
the squared lower shifts have bounded coefficients there, after
omitting $pt PT$. The row 28 therefore bounds the $A$ coefficient
of $w_*$ by $O(\sqrt{D_0}+|q e_4|)$. The rows 26 and 25 then
give $|q e_2|+|q e_1|=O(\sqrt{D_0}+|q e_4|)$ from $BS,BX$.
If $|q|l$ diverged this would contradict $e_4=o(l)$.

It follows that $Z_0,t,r$ are bounded. From (6), $p=O(1/l)$.
The $TS,TX$ coordinates of (5) bound $t e$ modulo $M$, so
$t=O(1/l)$ since $e_*$ is not proportional to $M$.
The $HS,HX$ coordinates next bound $r e$ modulo $L$, giving
$r=O(1/l)$ too. Consequently $e^2$ is bounded modulo $W$.
For $e=aQ+bS+cX$, the coordinates of its projection are
$$
             2ab-u a^2,\qquad 2ac-v a^2,\qquad 2bc-w a^2 .
$$
All are bounded. If $|b|$ has order $l$, the first and third
give $a,c=O(1/l)$, since $a=o(l)$. If $|c|$ has order $l$,
the second and third give $a,b=O(1/l)$. Taking $\lambda=b$ or $c$
proves the claimed description of $J$.

## 3. The limit and the two signs

Since $U_0^2\in E$, the divergent square can be removed from
$w_*$. The limit is of the form
$$
                N=I^2-2U_0 Z+w',\quad w'\in W .
$$
Absorb the $A$ coefficient of $w'$ by shifting the constant of
$I$. The corrected mean is $[\sqrt N]_+$ since the remaining
error has degree at most 26. All elements in $W$ up to degree 24
have zero row 23. This proves (3). These are independent conditions
since one can prescribe $[\sqrt N]_+$ and the remainder of degree
at most 27 freely in centered monic coordinates.

There is a second consequence if the rank in (8) of MIXED-25 holds,
using the independent columns modulo $V^2$ before multiplying by
$\Delta$. At a fixed regular real flag and output, comparison
modulo $V^2$ uniquely recovers $U$ and $q(pP+tT+rH+e)$ in (1)
by the same linear inverse, also at $q=0$. Thus finite limits of
opposite signs of $\Delta$ can coexist only at $q=0$.
Two finite possibilities with real and purely imaginary
half-differences would give $v_1^2+v_2^2\in W$ for real
$v_1,v_2\in V^+$. The $P^2$ coefficient forces both $P$ entries to
vanish. The $PT$ and $PH$ coordinates then kill the $A,B$
coefficients using $z'\ne0$. The $T^2,H^2$ entries force both
$T,H$ entries to vanish as well. Thus $v_1,v_2\in E^+$ and, after
the same constant shift, $R$ has degree at most 24. In particular
a sign change at a common finite regular limiting flag cannot by
itself carry a general target hypersurface.

In the unscaled final coordinates the hypersurface $q=0$ in the
ordered source is itself regular at a general point for the full
coefficient map. [mixed_terminal.py](mixed_terminal.py) uses the
same seed as MIXED-SCALAR, but the last two lower inputs are on
$V^+$ and the readout on $(A,B,V)$, with $B$ the unscaled difference.
Equating their $B$ coefficients gives Jacobian determinant 267
modulo 1009. This observation does not exclude a wall caused by a
different flag. [The local replay](mixed-25-replay.txt)
also checks the two other Jacobians of [MIXED-SIGNS](MIXED-SIGNS.md).
