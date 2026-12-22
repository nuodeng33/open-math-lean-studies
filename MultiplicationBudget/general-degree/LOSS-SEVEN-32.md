# Degree 32 with eleven linear conditions and first varying coefficient at degree 25

This is a six-product result. The title refers to a loss of seven **degrees**.
It concerns the A family and the ordinary Euclidean closure among degree-32
targets. There is no hypothesis about other multiplication budgets.

## 1. The lines in the statement

Use the twelve ordinary high coefficients $Y_{30},\ldots,Y_{19}$ of a
centered monic polynomial. Prescribe any affine line $U+sV$ with
$V_{30}=\cdots=V_{26}=0$ and $V_{25}\ne0$. Reparametrize so $V_{25}=4$.
We seek **one** value of $s$ which works for **all** choices of the nineteen
lower coefficients $Y_{18},\ldots,Y_0$ afterwards. The polynomial is in
the closure, so its approximating programs need not hold $U+sV$ fixed.

Use $c_j=[X^{8-j}]Y^{1/4}$, $2\le j\le13$, from the formal monic root
at infinity. There is no quadratic term in $s$ in these coordinates
because $7+7>13$. In order of increasing $j$ starting at 7 the velocities
are
$$
      (1,t,\dot h,m,n,r,d),\qquad h=c_9 .
$$
If $h$ vanishes anywhere on the line, that point already works by the
[quarter-root argument](../degree32/function-field-abc/DIRECT-MF-19/QUARTER-JUMP.md). Hence take $\dot h=0$
and $h\ne0$. In ordinary coordinates
$$
 t=V_{24}/4,\qquad V_{23}/4=3c_2,\qquad
 m=V_{22}/4-3c_2t-3c_3 .
$$
Only $d$ depends on $V_{19}$, with derivative $1/4$.

Use the polynomials $F,G,J$ of [the vertical construction](VERTICAL-LINES-32.md)
evaluated at $U$, in two real variables $a,\ell$. Along the line the
three equations are exactly $F+sA=G+sB=J+sC=0$ with
$$
\begin{aligned}
 A&=4a(t-\ell)-2m,\\
 B&=12a((t-2\ell)a+(t-\ell)\ell^2)-2r,\\
 C&=28a^3+(2c_2+80\ell^2-72t\ell)a^2+
            4a\ell(c_2-4\ell^2)(\ell-t)\\
   &\hspace{12mm}+n(8\ell^2-6a-c_2)-2d .
\end{aligned}
$$
A real solution suffices by the cited construction even if it is singular.

**Selection theorem.** Assume $A,B,C$ have no simultaneous real zero.
One common high point works for all lower coefficients in each of these cases.

1. $m\ne0$.
2. $m=n=0$ and $r\ne0$.
3. $m=0$, $nr\ne0$ and the sign test in §3 holds.

In case 1 the simultaneous-zero exception can affect at most **four**
choices of $V_{19}$ when all the other data are fixed. Indeed one needs
$\ell\ne t$, $a=m/(2(t-\ell))$, and
$$
  3m^2(t-2\ell)+(6m\ell^2-2r)(t-\ell)^2=0 .
$$
Each real root of this quartic excludes at most one $d$.
In cases 2 and 3 the only possible zeros of $(A,B)$ have
$\ell=t$, $a^2=-r/(6t)$ and require $rt<0$. Thus there are at most
two exceptional values in case 2. These are exclusions from the proof.
We have no implication that a target on any exceptional line is missed.

## 2. Lengths over the complex numbers and real solutions

Put $P=AG-BF$, $T=AJ-CF$. Their degrees in $a$ are seven and eight
with leading coefficients $224(\ell+2t)$ and $-1568$. The leading
coefficient of $F$ in $a$ is 56 at degree five.
The two plane systems $(P,T)$ and $(A,F)$ have respective total finite
complex intersection lengths
$$
 \begin{array}{c|rr|r}
 & (P,T)&(A,F)&\text{difference}\\\hline
 m\ne0&99&12&87\\
 m=n=0,\ r\ne0&87&6&81
 \end{array}
$$
Here length counts points with local algebra multiplicities. For example
reduce modulo the monic associate of $T$. Multiplication by $P$ acts on
a free module of rank eight over $\mathbb C[\ell]$. Its determinant is
a nonzero constant times the resultant. Smith normal form identifies
the complex dimension of the cokernel with the degree of this determinant.
The cokernel is the quotient by $(P,T)$. This reasoning also applies to
$(A,F)$ using $F$. No root due solely to a vanishing leading coefficient
of $P$ is counted.

Suppose there is no genuine real solution of the three equations.
At a real intersection of $(P,T)$ one must have $A=0$ since otherwise
$s=-F/A$ solves the equations. Thus $F=0$ because at least one of $B,C$
is nonzero. Conversely every zero of $(A,F)$ is in $(P,T)$.
At a common real point $BJ-CG\ne0$, since otherwise $G+sB=J+sC=0$
is solvable. The matrix taking $(A,F)$ to $(P,T)$ is then a unit in
the local ring, so the two local lengths agree. Nonreal points occur
in conjugate pairs of equal length. Both differences in the table are
odd, a contradiction. This uses local intersection lengths, not the
assumption that a real root of a resultant gives a real $a$.

### Computation of the lengths

The $\ell$-leading terms of $\operatorname{Res}_a(F,A)$ are
$-2048m\ell^{12}$ for $m\ne0$ and $-2048h\ell^6$ for $m=0$.
For $(P,T)$ use the product of $T$ over the seven roots of $P$,
times $224^8(\ell+2t)^8$. Let $\ell\to+\infty$. With $a=z\ell^2$,
$$
\begin{aligned}
 P/\ell^{15}&\to112z^3(2z^4-24z^3-90z^2-40z-3),\\
 T/\ell^{16}&\to-112z^3(14z^5-308z^3-252z^2-47z-2).
\end{aligned}
$$
The two bracketed polynomials are coprime and the quartic has four
distinct nonzero roots. These four branches contribute $4\cdot16$.

When $m\ne0$ take $a=z\ell^{1/2}$. Then
$$
 P/\ell^{21/2}\to-24z(14z^2+m),\qquad
 T/\ell^{23/2}\to32z(7z^2-m).
$$
The nonzero pair contributes 23. At $a=z\ell^{-7}$ the limits of
$(P/\ell^3,T/\ell^4)$ are $(4hm-24mz,12hm-32mz)$.
The last root tends in this scale to $z=h/6$, with second limit
$20hm/3\ne0$. Hence the total degree is $8+64+23+4=99$.

When $m=n=0$, $r\ne0$, take $a=z\ell^{-1/2}$. Then
$$
 P/\ell^{15/2}\to8z(r-42z^2),\qquad T/\ell^{17/2}\to224z^3 .
$$
The nonzero pair contributes 17. At $a=z\ell^{-7}$ the limit of
$P/\ell$ is $4r(2z-h)$, with root $z=h/2$. On this branch
$G/\ell^3\to4h$, $J/\ell^4\to2h$, $A\sim-2h\ell^{-6}$,
$B\to-2r$ and $C=O(1)$. Using $P=0$ gives
$T=A(J-CG/B)\sim-4h^2\ell^{-2}$. The degree is $8+64+17-2=87$.
Every selected limiting root is simple in its scale, so the implicit
function theorem in $\ell^{-1/2}$ supplies all seven branches including
the nonreal ones.

## 3. A signed intersection when $m=0$ and $nr\ne0$

Put $L=0$ if $rt\ge0$. For $rt<0$ put
$$
 C_\pm=C(\pm\sqrt{-r/(6t)},t),\quad
 L=-\operatorname{sgn}(t)(\operatorname{sgn}C_++\operatorname{sgn}C_-).
$$
The assumption on $A,B,C$ makes both signs well-defined and nonzero.
The sufficient test in case 3 is
$$
 \boxed{\quad
 \operatorname{sgn}(n)(\operatorname{sgn}(r)-\operatorname{sgn}(h))\ne L.
 \quad}
$$
In particular the test is automatic for $rt\ge0$ and $rh<0$.

Suppose again that there is no genuine real solution. For each real
root of $P$ in $a$ at a given $\ell$, away from $(A,B)=0$, put
$$
 s=-\frac{AF+BG}{A^2+B^2},\quad j=J+sC,\qquad
 W(\ell)=-\tfrac12\sum_{P(a,\ell)=0}\deg_a(P)\operatorname{sgn}j .
$$
The degree in the sum is the local real mapping degree, equal to the
sign of $P_a$ at a simple root, zero at even multiplicity and the sign
of the first nonzero coefficient at odd multiplicity. The sum is over
distinct real roots. Under the supposition $j$ cannot vanish. On any
small interval of $a$ containing a cluster of bounded roots with $j$
of fixed sign, the sum of the local degrees is half the difference
of the two endpoint signs of $P$. Thus changes in $W$ can come only
from infinity or from $(A,B)=0$. The polynomial in $a$ is never
identically zero. Indeed it could vanish identically only at $\ell=-2t$.
For $t=0$ there $P=2rF$ is nonzero. For $t\ne0$ the pair $(A,B)$
never vanishes there. If the entire line were in $P=0$, the continuous
$j$ on it would have $j=T/A\sim -1568a^7/(12t)$ at its two ends.
There would already be a genuine real solution by the intermediate
value theorem.

**Escape to infinity.** This is possible only at $\ell=-2t$.
Let $v=1/a$, $\widehat P=v^7P$, $\widehat T=v^8T$ and
$\widehat A=vA$. If $t\ne0$, at $v=0$ we have
$\widehat A=12t$, $\widehat T=-1568$.
At a simple nearby root,
$$
 -P_a=v^{-5}\widehat P_v,\qquad j=v^{-7}\widehat T/\widehat A.
$$
Thus the sign of the product is the local degree of $\widehat P$
times a fixed sign, since $v^{-12}>0$. The same follows at a multiple
root by change of orientation and the sign of $v^7$. There is no jump.
If $t=0$ then
$$
 \widehat P=224\ell+112r v^2+O(\ell v)+O(v^3).
$$
The escaping graph satisfies $\ell\sim-rv^2/2$. On it $A\sim2rv$,
$P_a\sim-224r v^{-4}$ and $j\sim-784v^{-9}/r$.
The two escaping roots occur on the same side with opposite contributions.

**The finite crossings.** They exist only at $rt<0$. At each,
$\ell=t$, $a^2=-r/(6t)$, the determinant of $(A,B)$ with respect
to $(a,\ell)$ is $-96ta^2\ne0$. The two values $F,G$ cannot both
vanish here since $C\ne0$ would then solve the last equation.
By the implicit function theorem the local curve $P=0$ is
parametrized by $(A,B)=v(F,G)$ where $s=-1/v$ for $v\ne0$.
Its $\ell$-coordinate cannot be constant. If it were, $A=0$ would
force $F(a,t)=0$ along a nonconstant arc, impossible by its leading
coefficient. Differentiating gives
$$
 \ell'(v)=P_a/\det\big(D(A,B)-vD(F,G)\big).
$$
As $j=J-C/v$, the local summand of $W$ equals half the sign of
$\ell'(v)\det(D(A,B))C/v$. Write $\ell(v)-t\sim qv^e$,
$q\ne0$, $e\ge1$. At odd $e$ one root occurs on each side,
at even $e$ two on one side. Either way the right limit minus the
left limit is $\operatorname{sgn}(C\det(D(A,B)))$ at this crossing.
The sum of these jumps is $L$.

**The two ends.** The four outer branches are as in §2. The real
ones make identical contributions at both ends since $P_a$ and
$j=T/A$ there each have a nonzero leading coefficient at power
$\ell^{13}$. The pair $a^2\sim r/(42\ell)$ is real at the end
$r\ell>0$ only. There $P_a\sim-16r\ell^8$,
$T\sim-32na\ell^{10}$ and $j\sim8n\ell^9$.
This pair contributes $\operatorname{sgn}(nr)$ to the difference.
The last branch has $a\sim(h/2)\ell^{-7}$, $P_a\sim8r\ell^8$,
$s=-G/B\sim2h\ell^3/r$ and $j\sim16nh\ell^5/r$.
It contributes $-\operatorname{sgn}(nh)$. Thus
$W(+\infty)-W(-\infty)=\operatorname{sgn}(nr)-\operatorname{sgn}(nh)$
would have to equal $L$, contrary to the test.

## 4. Reproduction and further cases

Run `python -B loss_seven32.py` with SymPy, python-flint and
assertions enabled. The [script](loss_seven32.py) checks the
symbolic coefficients, branch limits and rational examples in
[the replay](loss-seven32-replay.txt). At each example the number
of real roots recorded counts roots in the elimination coordinate,
with multiplicities. Only the length argument transfers parity to
real triples.

The [independent audit](LOSS-SEVEN-32-AUDIT.md) rederives the rows
from the raw seven equations. It computes lengths by multiplication
matrices, gives an additional Cauchy index test when $m=0$ and
$nr\ne0$, treats transverse simultaneous zeros of $A,B,C$, and
extends the analysis to $m=r=0$. The tests are sufficient and do
not exhaust the degree-25 directions.
