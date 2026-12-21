# Two orders at degree 56 with a shared six-product space

Use (1)–(5) of [SHARED-INTERVAL](SHARED-INTERVAL.md), including its symbols
$Z,Y,N,L,H,T,h,\bar H,A,B,r,\tau,a,a_0,\xi,n_1,p(\ell),\theta,M_Z$.
The 32 prescription is through 19 and the 44 prescription through 18.
As there, the first marked product is used by the C continuation from
five products to six. For the 56 prescription through 43 keep all six
actual products making $\mathcal W$, and choose the last two gates
in order 38 or 41. These orders replace gate seven. They do not retain
the entire seven-product space. Put
$$
 U=u-2d,\qquad D=v-2e,\qquad
 \psi=X^4+(u-d)X^2+(v-e)X,\qquad
 \Theta=AX^2+BX,\qquad H=\bar H+(\Theta-r\psi)/4.
$$
The symbol $D$ here denotes a scalar, not the quotient in §5 of
SHARED-INTERVAL. Assume its logarithmic conditions (1) and $h\ne0$.

**Result.** Both orders admit the same criterion below. On the stratum
$A\delta\ne0$, $p(\ell_1)>0$ it is necessary and sufficient for
simultaneous matching. In particular let
$$
                    z=UD/h.
$$
If $-1/4<z<2$ and $U\ne0$, every compatible triple of prescriptions
is possible, including arbitrary values of the seven rows at
$N_{49},\ldots,N_{43}$ subject to (1). The parameter $r$ can escape
on either tail. If $z<-1/4$ or $z>2$, no unbounded sequence in $|r|$
is possible at fixed such targets in either order, even allowing
singular markings. This is not a claim of impossibility at finite $r$.

## 1. Two octics and a cancellation

Set
$$
   S=N/Y,\qquad K=Z^2/Y,\qquad J=F/G=L+c+O(X^{-2}).
$$
Use $\simeq$ for equality through the residue modulo $\langle 1,L\rangle$.
Use $D_1$ for the degree-eight operand of the lower C program, $D_2$
for the degree-eight operand at 56. Both belong to $H+E$. Let
$\alpha,\beta$ be the two coefficients of $G$ in the degree-24 factors
at 56 relative to $F$. By [SEVEN-ENDINGS](SEVEN-ENDINGS.md) (2) the condition is
$$
               S\simeq D_2(J+\alpha+\beta+\alpha\beta/J).          (8)
$$
Indeed all inner and outer corrections affect at most the two
discarded directions and lower terms. For the converse implementation
multiply the three actual polynomials
$$
     F+\alpha G+\gamma T,\qquad F+\beta G,\qquad D_2+\lambda .
$$
After division by $Y$ the change from $\lambda$ supplies
$\lambda L+\lambda(c+\alpha+\beta)$ through the residue. The change
from $\gamma$ supplies exactly $\gamma$ there, since its numerator
has degree 44 with missing row 43. This works in either order with
the given $F,G$. The two genuine products constructed in §2 of
SHARED-INTERVAL yield the whole space $\mathcal W$, even if neither
$\alpha$ nor $\beta$ is a pencil marking. No extra multiplication is
used to supply these factors.

Since the lower mark is real and matched through 19,
$$
       Z-D_1(F+\ell_1G)\quad\text{has degree at most 20
       with zero row 19.}
$$
This includes the freedom of changing the marked representative
by an element of $V$. Consequently
$$
 K/D_1^2=J+2\ell_1+\ell_1^2/J+E_{-8},\qquad
       \deg E_{-8}\le-8,\quad (E_{-8})_{-9}=0 .                   (9)
$$
The error from replacing $Y$ by $FG$ starts still lower. Multiplying
by $D_2$ turns this error into at most a constant with zero residue.
Moreover $D_2/J-D_2/L$ has the same property. Set
$$
      t_0=\alpha+\beta-2\ell_1,\qquad
      u_0=\alpha\beta-\ell_1^2.
$$
Equation (8) becomes
$$
                S\simeq D_2 K/D_1^2+t_0D_2+u_0D_2/L .             (10)
$$
Constant changes in the octics are harmless here. For a change of
$D_1$, the first-order term uses $(D_2/D_1)(K/D_1^2)$, which is $L$
plus a constant and terms of degree at most $-2$, since the two
octics have identical logarithmic heads. The next term has degree
at most $-4$. Thus we can write
$$
          H_c=2D_1-D_2,\qquad D_1=H_c+P,\qquad D_2=H_c+2P
$$
with zero constants in all three. Here $P\in E^+$.
The key identity is
$$
 \frac{D_2 K}{D_1^2}=\frac K{H_c}-\frac{P^2 K}{H_c D_1^2}
                \simeq\frac K{H_c}-\frac{P^2 L}{H_c}.             (11)
$$
Indeed $K/D_1^2-L$ has degree zero with missing next term.
The error after multiplication by $P^2/H_c$ is therefore harmless.
Also $D_2/L\simeq H_c/L$.

## 2. A scalar quadratic and signs

The three entries of $H_c\in \bar H+E^+$ and $t_0$ are determined
uniquely by setting rows $8,6,5,3$ of
$$
                       R=S-K/H_c-t_0H_c
$$
to zero. Changing $H_c$ by $f\in E^+$ adds $Lf$ in those four rows
of $S-K/H_c$, since $K/(H_c(H_c+f))$ is $L$ plus a constant up
to terms of degree at most $-2$. The quadratic change at degree
four misses degree three. After removing the octic at 8 this is
the determinant $-h$ of SEVEN-ENDINGS. All higher rows and row 7
already agree by the logarithmic assumptions.

Define
$$
 \mathcal T(W)=\left(W_{-2},W_{-3},
 \frac{W_{-5}+(u-d)W_{-3}+(v-e)W_{-2}}h\right),\quad
 (A_c,B_c,r_c)=\mathcal T(K/H_c^2).
$$
Use a new scalar $p$ unrelated to $p(\ell)$, and set
$$
 P=p\psi+qX^2+sX,\quad b=t_0-p,\quad
 C=u_0+2pt_0-p^2,\quad
 R'_2=R_2-dR_4,\quad R'_1=R_1-eR_4,\quad l_0=\mathrm{res}(R)/h.
$$
Then the equations and the recovered parameters are
$$
 \begin{gathered}
 R'_2=UC+2bq,\qquad R'_1=DC+2bs,\qquad C=2pb+l_0+2qs/h,          (12)\\
 A=A_c-2q,\qquad B=B_c-2s,\qquad r=r_c+2p,\qquad
 u_0=C-2pt_0+p^2 .                                                  (13)
 \end{gathered}
$$
To check the terms from the square in (11) use
$$
 L\psi/H_c=1+\kappa X^{-4}-hX^{-5}+O(X^{-6}).
$$
In fact the cubic entry of $L\psi-H_c$ is $-h$. Thus $P^2L/H_c$
has positive part $p^2\psi+2p(qX^2+sX)$ and residue $-hp^2+2qs$.
The term $2qs$ is essential. The $q^2 X^4$ term gives a constant
and no residue. Using these facts in (10)–(11), and
$\psi=L+UX^2+DX$, gives (12). To check (13), the change in
$\mathcal T(K/H_c^2)$ on adding $P$ to $H_c$ comes solely from
$-2LP/H_c$. The quadratic correction starts at $-4$ and misses
$-5$. This gives the three entries in (13) by (9).

For $b\ne0$, choose $p$, solve
$$
      (R'_2-UC)(R'_1-DC)=2h b^2(C-2pb-l_0)
$$
and recover $q,s$ from the linear equations. For $b=0$ instead use
the first two linear comparisons and the prescribed product $qs$
directly. Apply SHARED-INTERVAL (4) at (13), taking either real
$a_0$ and then $\ell_1=\theta-a$. Require
$$
        \theta^2-4M_Z>0,\qquad A\delta\ne0,\qquad
              t_0^2+4\ell_1t_0-4u_0\ge0.                          (14)
$$
The last expression is exactly $(\alpha+\beta)^2-4\alpha\beta$,
including the cross term. It allows a double root. In the stated
stratum this proves the criterion: SHARED-INTERVAL supplies the
actual marked pair and the lower octic. Its positive part must be
$H_c+P$ because (9) fixes the tag and the map (13) is one-to-one.
Choose the roots with sum $t_0+2\ell_1$ and product $u_0+\ell_1^2$.
The products following (8) then supply the requested upper rows.
The equations and weak marking sign remain necessary at degeneracies,
but this proof of sufficiency uses the stated guards.

## 3. The angular range

The estimate on $M_Z$ must now allow $A,B$ to vary. Write
$E_0=(\Theta-r\psi)/4$ so $H=\bar H+E_0$. Then the exact expansion is
$$
 M_Z=M_Z|_{\bar H}
 -\frac{2}{h}\mathrm{res}\frac{Z E_0}{\bar H^3 L}
 -\frac{3r^2}{16}+\frac{3AB}{8h}.                                                  (15)
$$
Indeed the quadratic term of the reciprocal uses
$3\mathrm{res}(LE_0^2/\bar H)/h$. All differences beyond that leading
multiplier have degree at most zero with missing next coefficient.
Here $\mathrm{res}(L\psi^2/\bar H)=-h$ and the mixed term in $\psi\Theta$
has zero residue. But $\Theta^2$ has cubic term $2ABX^3$, giving
$\mathrm{res}(L\Theta^2/\bar H)=2AB$. Higher powers do not contribute.
The value of $\theta$ is constant by SHARED-INTERVAL §4.

For $|p|$ large put $C=p^2 c'$, $z=UD/h$. The limiting equation is
$$
                      c'=-2+z(c')^2/2.
$$
If $-1/4<z<2$, take $c'=-4/(1+\sqrt{1+4z})$. It is simple and
strictly below $-1$, including $c'=-2$ at $z=0$.
The implicit function theorem applies at $1/p=0$. Consequently
$$
 \frac{q}{p}\to\frac{U c'}2,\quad
 \frac{s}{p}\to\frac{D c'}2,\quad
 \frac rp\to2,\quad
 \frac{A}{p}\to-U c',\quad
 \frac{B}{p}\to-D c',\quad
 \frac{M_Z}{p^2}\to-\frac34+\frac{3z(c')^2}8=\frac34(c'+1) .
$$
In particular $U\ne0$ supplies the first guard $A\ne0$.
If $U=0$ the same proof still works unless both $A_c$ and $R'_2$
are zero, since $A=A_c-R'_2/b$ then.
By SHARED-INTERVAL (4),
$$
 \frac{M_Z-M_{\min}}{p^2}\to
      \frac34-\frac{3z(c')^2}8=-\frac34(c'+1).
$$
The first equality uses $r/p\to2$, not a limit with $A,B$ fixed.
Both roots of that equation become available. Since $n_1=(\tau-a_0)/3$,
$$
 \frac{n_1^2}{p^2}\to-\frac38(c'+1),\qquad
 \frac{j}{hp^2}=\frac{M_Z-\theta n_1+n_1^2}{p^2}
                  \to\frac38(c'+1) .
$$
Thus $\delta/p^2\to-3(c'+1)/2>0$, and
$(\theta^2-4M_Z)/p^2\to-3(c'+1)>0$. The sign of $h$ cancels
in these tests. It enters the range only through $z=UD/h$. The last sign of (14) divided by $p^2$
tends to $-4(c'+1)>0$. All three guards hold on both sufficiently
distant tails of $p$, equivalently of $r$.

For $z<-1/4$ or $z>2$, suppose $|r|$ tends to infinity for a
sequence of exact joint matches. Then $|p|$ tends to infinity and
$z$ is nonzero. The quadratic in $c'$ has limiting leading coefficient
different from zero, hence along a subsequence $c'$ has a finite real
limit satisfying the displayed quadratic. For $z<-1/4$ there is no
real root. For $z>2$ both roots have $c'>-1$ and give a negative
limit of $(M_Z-M_{\min})/p^2$, which is impossible. This excludes
escape of this coordinate. It does not rule out finite choices
of $p$ or settle the right endpoint.

## 4. Left endpoint

Use $b=t_0-p$ and put
$$
 k=(U R'_1+D R'_2)/(2h),\quad g=(U R'_1-D R'_2)/(2h).
$$
Before dividing by $p^2$ the quadratic in §2 reads
$$
 z C^2-2(b^2+k)C+R'_1R'_2/h+4t_0 b^3-4 b^4+2 l_0 b^2=0.
$$
Its discriminant divided by four is
$$
 (1+4z)b^4-4z t_0b^3+(2k-2z l_0)b^2+g^2.
$$
At $z=-1/4$ this becomes $t_0 b^3+(2k+l_0/2)b^2+g^2$.
Thus if $t_0$ is nonzero there is one escaping tail, with $b$ of
the sign of $t_0$. If $t_0=0$, both tails work exactly when
$2k+l_0/2\ge0$. Otherwise there is no escape. On every real tail,
including a repeated quadratic root, $C/p^2\to-4$, so the strict
marking and final factor signs follow from §3 without requiring
a simple limit root.

The full closure consequence with all seven possible continuations
is [THREE-HEADS](THREE-HEADS.md). Two independent implementations
of the Laurent comparisons are [shared_escape.py](shared_escape.py)
and [shared_hole.py](shared_hole.py), with complementary inputs
and [joint replay](shared-heads-replay.txt).
