# The two roots at 44 and the singular final-factor equations

Use $H,L,T,V,V_8,P,Y,b,C,R,J=L+c+O(X^{-2}),M$ from
[the five-product inverse](FIFTH-MARK.md). We require $h\ne0$
and the three logarithmic head identities there. Fix a root $b$
of its equation (6), writing $\bar b$ for the other root, counted
with multiplicity. This notation does not mean complex conjugation.
All polynomial parts below include the constant.

## 1. The other root reads off the second mark discriminant

In the basis of [PENCIL-44](PENCIL-44.md) write
$$
 \begin{aligned}
 P&=T^2+T(aH+e_0)+mH^2+\cdots,\\
 [C]_+&=T R_0+nH^2+\cdots,\qquad R_0\in H+E,\quad e_0\in E .
 \end{aligned}
$$
The omitted parts have degree at most twelve with missing row 11.
Use a zero constant in $R_0$ and $e_0$ if needed. Since
$\operatorname{res}(P/T)=mh$ and $\operatorname{res}(C/T)=nh$,
$a,m,n$ require only top data. Put $p_1=a^2-4m$. One has
$$
 \boxed{\quad\bar b=n-a/2,\qquad
 p(\lambda)=(\lambda-2\bar b)^2+p_1-4\bar b^2,\qquad
 \det M=h^2 J_{-2}(p_1-4\bar b^2)/4.\quad}                        \tag{1}
$$
Here $p$ is the first square coordinate for the pencil
$P+\lambda[C]_+$, and $J_{-2}$ denotes the coefficient at $-2$.
The last identity connects the singular linear systems to the
[discriminant of the real positions](HIGH-PAIR-44.md).
In particular a real second position with $p>0$ need not make
the linear system invertible.

For the first identity substitute $Y=C(P+bC)$ in the derivative
of (6) of the main note. The terms $C^3/(HP^2)$ and $C^4/(HP^3)$
have respective residues $h,0$ by their degrees and three drops.
Thus $f'(b)=2bh-\operatorname{res}(C^2/(HP))$. Up to terms of
degree at most zero with no residue,
$$
 \frac{C^2}{HP}=\frac{R_0^2}H+\frac{2nR_0}L
             -\left(\frac{R_0}H\right)^2 \frac{aH+e_0}L .
$$
The three residues are $0,2nh,-ah$. Indeed $R_0-H,e_0\in E$
and all relative corrections beginning at order four miss order
five. Now use $f'(b)=2h(b-\bar b)$. The first square coordinate is
$(a+\lambda)^2-4(m+\lambda n)$, proving the second identity.

## 2. Four linear pivots and the determinant

Write $u'=xT+yH+zL+d_2X^2+d_1X+d_0$ in (8) of the main note.
In the first four equations solve for $y,d_2,d_1,d_0$ with pivots
$h,1,1,1$. In fact $\operatorname{res}(HR)=h$ and
$(L+c)R=1+O(X^{-6})$. This gives
$$
 u'=u_0+xu_1+z(L+c),\qquad u_0\in V_8,\qquad u_1\in T+V_8 .
$$
Set
$$
 Q=[TR]_+-\frac{\operatorname{res}(TR)}h[HR]_+,\qquad
 j=\operatorname{res}(JQ),\qquad A=J_{-2}.
$$
Then $Q\in H+E$ and $u_1=[JQ]_+$, since
$u_1 R-Q=O(X^{-5})$ by construction. The column of $u_1$ at
row five is $-j$, and the $L+c$ column in rows five and six is
$(0,-A)$. Reordering the columns from $(T,H,L,X^2,X,1)$ to
$(H,X^2,X,1,T,L)$ gives sign $-1$. Hence $\det M=-hjA$.

To compute $j$, note that $[JR_0]_+\in V$. Indeed write
$J R_0=P/T-J(C-TR_0)/T+2b C/T$.
Here $[P/T]_+\in T+V_8$, $[C/T]_+\in V_8$, and
$[J(C-TR_0)/T]_+\in V_8$ since $[JH/L]_+\in H+E$ and the
remaining terms have degree at most four with no cubic coefficient.
The unique element of $H+E$ modulo constants with this property
is $Q$. On differences in $E$ the projected map is multiplication
by $L$ modulo $V$ in degrees $6,5,3$ after reducing row 8.
Its determinant on $L,X^2,X$ is $-h$ as in
[SEVEN-ENDINGS §1](SEVEN-ENDINGS.md). Thus $j=\operatorname{res}(JR_0)$.
For the residue, the terms in $C-TR_0-nH^2$ are multiples of
$T$, members of $H\Pi_2+\Pi_6$, or negative powers. The first
group contributes a multiple of $\operatorname{res}J=0$, and
on the second $J/T=1/H+O(X^{-12})$ gives zero residue.
The same identity for $JR_0$ therefore gives
$$
 j=h(m+2bn)-n\operatorname{res}(JH/L).
$$
The constant $c$ in $J$ satisfies $c=a+2b-n-r$, where $r$ is the
coefficient of $X^4$ in $R_0-H$. To verify
$\operatorname{res}(JH/L)=(a+2b-n)h$ directly, write
$J=L+c+A X^{-2}+B X^{-3}+O(X^{-4})$
and write $C_5=J_{-5}$. In $[JR_0]_+$ the vanishing
of rows $6,5,3$ after reducing by $T,H$ gives
$$
              rh=C_5+(H_6-d)B+(H_5-e)A .
$$
This yields $\operatorname{res}(JH/L)=(c+r)h$.
Consequently $j=h(m-an+n^2)=h(\bar b^2-p_1/4)$ as required.

## 3. A final test valid even at rank loss

Use only the first four linear equations so far. With
$y_0=\operatorname{res}(C)/h$, put
$$
 \begin{gathered}
 G_0=[C]_+-y_0[HR]_+,\quad F_0=P+bG_0+u_0,\quad
 F_1=u_1-bQ,\quad W_0=L+c-b,\\
 G=G_0-xQ-z,\qquad F=F_0+xF_1+x^2+zW_0 .
 \end{gathered}
$$
These formulas include every solution by (4) of the main note.
Conversely they are legal operands once the second mark exists.
The remaining condition is exactly $FG-Y=0$ modulo $V$. Its expansion is
$$
 F_0G_0-Y+x(F_1G_0-F_0Q)+x^2(G_0-F_1 Q)
           +z(W_0G_0-F_0)-xzW_0Q=0\pmod V.                         \tag{2}
$$
The terms in $x^3,x^2z,z^2$ and the omitted $-xzF_1$ are all
old readouts. If the three remaining linear equations in (8) of
the main note have positive rank in $(x,z)$, one has at most a
line to check. After substitution test univariate quadratics,
retaining the whole line if they vanish identically.

Here is a reduction covering rank zero too. The $x^2$ column has
degree at most 16 and misses slot 15, by the common logarithmic
head of $G_0$ and $F_1Q$. The mixed column has degree at most
12. The $z$ column in rows 18, 17, 15 has first nonzero entry
$-A$, then $-B$ if $A=0$, then $-C_5$ if $A=B=0$.
Indeed $F_0/G_0=J-b+O(X^{-12})$ and $G_0$ has zero row 19.
If any such entry is nonzero solve for $z$ affinely in $x$ and
use (2). If all three vanish, $Q$ is $H$ plus a constant by the
formula for $Q$ and $J=L+c+O(X^{-4})$ with vanishing $-5$ slot.
Thus $W_0Q\in V$. Project the vector quadratic in $x$ modulo the
constant $z$ column, then recover $z$ by linear algebra. A zero
column leaves $z$ free. This covers all ranks using at most one
univariate quadratic followed by substitution in the other tests.

## 4. Real mark test with vanishing square coordinates

Use the six coordinates $(p,x,y,r,s,z)$ of the square test in
[PENCIL-44](PENCIL-44.md) at a finite nonzero position $\lambda$.
With $U=H_6-2d$, $D=H_5-2e$ they must be
$$
     a^2,\ 2a l,\ 2a m,\ 2c l-Uc^2,\ 2c m-Dc^2,\ 2lm-hc^2 .
$$
For $p<0$ reject. For $p>0$ set $B_0=(xy-2pz)/(2hp)$.
Require $B_0\ge0$ and a common scalar $\beta$ with
$$
     \beta^2=B_0/p,\qquad \beta x=r+U B_0,\qquad \beta y=s+D B_0 .
$$
This works also at $x=y=0$, by taking $a=\sqrt p$,
$l=x/(2a),m=y/(2a),c=a\beta$. At $p=0$ require $x=y=0$.
For $r=s=0$ one may take $c=0$ and $2lm=z$. Otherwise require a
positive root $B_0$ of
$$
                   (r+U B_0)(s+D B_0)=2B_0(z+h B_0).
$$
Take $a=0,c=\sqrt{B_0}$ and solve the two linear equations for $l,m$.
Thus existence at any finite nonzero position uses only a univariate
sign test, with $p=0$ checked at at most two positions.

For a direct $12$ by $8$ product instead of the repeated head, one
may test $[C]_+-T R_0\in V+R_0 V_8$ by linear algebra. This follows
by expanding $(T+v)R_0$ and using uniqueness of the four $T$ columns
in the quotient basis. It is a different history, not needed for the
generic seven-product problem.

## 5. The quadratic part of the twelve remaining rows

Assume $\det M\ne0$ and use the graph of [§5](FIFTH-MARK.md#5-a-quadratic-graph-with-nine-free-rows)
at fixed data through degree 27. For the increments in the nine
middle entries use the linear coordinates
$$
  \delta u'=xT+yH+e,\qquad
  \delta G=-x[TR]_+-y[HR]_++l,\qquad e\in E,\quad l\in\Pi_2 .
$$
Here $x,y$ are increments. These forms follow from (9) of the
main note. The map to the nine numbers displayed is injective
because fixed $u',G$ fix $F$ and the nine middle entries.
It is therefore an isomorphism. Let $G_*$ be the operand at the
origin of the increments. The vector quadratic part is
$$
    x^2G_*+\delta G(\delta u'+b\delta G)\pmod V .                   \tag{3}
$$
The cubic term is old. The leading $TH$ terms cancel. The result
has degree at most 16 and misses slot 15. In addition its residue
after division by $H$ is zero, since it belongs to $V^2$.
This gives three independent affine observations on the twelve
rows, the first two at 17 and 15 and the third with pivot at 7.
In row 16 the quadratic part is $(a+3b)x^2-2xy$.

**Rank.** The span of (3) has dimension nine for $a+b-2n\ne0$
and eight otherwise. Its common radical, the kernel of the
polarization against every other vector, consists of just
the two constants in $e,l$.

For the span, pairing $e$ with $\delta G$ gives exactly the five
directions $HX^2,HX,LX^2,LX,X^3$ modulo $V$, since $\delta G$
spans $V_8$ and the expression of $L^2$ involves just these
directions modulo $V$. Pairing $x$ with the two nonconstant entries
of $l$ adds $TX^2,TX$. On the remaining two coordinates $TL,H^2$
the $xy$ and $x^2$ terms give respectively
$$
                        (-1,-1),\qquad(r+c,n+b).
$$
Indeed $[TR]_+=H-cX^4+O(X^2)$, $[HR]_+=X^4+O(X^2)$, and
the $T$ and $H^2$ coordinates of $G_*$ are as in §1.
All other pairs contribute zero to this quotient. The difference
$r+c-n-b=a+b-2n$ proves the span assertion. The sum of the two
coordinates gives the stated row-16 formula since all previous
directions have lower degree. Independence of these nine
directions follows from the quotient basis in PENCIL-44.

For the radical, pairing first with arbitrary $e$ requires
$X\delta G,X^2\delta G\in V$. The missing degrees 9, 5 and 3
force $\delta G$ constant and hence $x=y=0$. In detail, use $X$
on the octic, quartic and quadratic coefficients, then $X^2$ on
the linear one. Pairing with arbitrary $l$ similarly forces $e$
constant. Conversely both constant directions are in the radical.

## 6. Independent arithmetic check

[This script](catalan_tail.py) uses python-flint rational arithmetic
with no project imports. It recursively solves for $C$ and $R$ in
reversed coefficients, checks the determinant and root formulas,
and verifies all 45 diagonal and mixed second differences at the
example of [the main note](FIFTH-MARK.md). It checks the rank
nine, common radical, three affine observations and the
quadratic part at row 16. The tests of the
direct product have matrix and augmented ranks 4 and 5 for both roots.
[Replay](catalan-tail-replay.txt).
