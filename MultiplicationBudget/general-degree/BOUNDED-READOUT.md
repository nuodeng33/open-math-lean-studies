# The eight bounded-readout boundaries of the two six-product axis curves

Use (1) of [SIX-CIRCLE](SIX-CIRCLE.md) at a general centered monic
real $Y$ of degree 32. Write $a,b$ for the coefficients of the two
corrections there. This note concerns the two curves $a=0$ and $b=0$.
An escaping half-branch goes to infinity in the original 33 real
coordinates. Call it bounded in readout if the **polynomial** $W$
stays bounded in coefficient norm. All branches are taken semialgebraic
locally at their ends. No bound on the original prefix, operand
vectors or readout lists is assumed.

**Theorem.** All escaping half-branches bounded in readout are paired
by eight explicit square systems. At a general $Y$ each system has
a finite list of regular points and each real point gives precisely
two half-branches over the **same** $Y$. The table gives the sign
changes between the two halves. Here $h$ is the prefix residue and
the last sign is that of the remaining correction.

| System | Axis | Limit or rescaling | $h$ | Correction |
| --- | --- | --- | --- | --- |
| X1 | $a=0$ | $1/q\to0$ with $h\ne0$ at the limit | same | same |
| X2 | $a=0$ | $h\to0,\ C\ne0$ at the limit | flips | same |
| X3 | $a=0$ | $1/s\to0$ | flips | same |
| Y1 | $b=0$ | $h\to0,\ C\ne0$ at the limit | flips | flips |
| Y2 | $b=0$ | $1/q\to0,\ \lambda-s\to0$ | same | same |
| Y3 | $b=0$ | $1/q\to0,\ \lambda-s$ finite nonzero | same | flips |
| Y4 | $b=0$ | $1/s\to0,\ sh$ finite nonzero | flips | same |
| Y5 | $b=0$ | $1/s\to0,\ sh\to0$ | same | flips |

The two halves may lie in different real components of the original
affine curve. The classification is for the original charts, including
the scale of the corrections. It leaves all tails with unbounded $W$
to investigate. Section 6 gives a consequence for the two sectors
of [SIX-ENDS](SIX-ENDS.md).

## 1. A change of basis and three remaining equations

Use $S=X^2,\ E=\langle1,X,S,X^4\rangle$, and put
$$
\begin{gathered}
 H=X^8+uX^6+vX^5+zX^3,\quad L=X^4+dS+eX,\quad U=u-2d,\quad V=v-2e,\\
 h=z-ue-vd+2de,\qquad r=d(U+d),\quad t=e(V+e)-dr,\quad n=-er,\\
 K=rL+tS+nX,\qquad L^2=H-U LS-V LX-hX^3+K .
\end{gathered}
$$
Here $H$ denotes the reduced octic. Use $H_o$ for the octic of
SIX-CIRCLE. With $H_o=H+\lambda X^4+\mu S+\nu X$ put
$$
 A=\mu-(d+U)\lambda,\qquad B=\nu-(e+V)\lambda,\qquad C=-h\lambda,
 \qquad Z=A LS+B LX+C X^3,\quad T=HL+Z.
$$
Then $H_o=H+\lambda(L+US+VX)+AS+BX$ and
$H_oL=T+\lambda H+\lambda K$. The latter change is absorbed inside
the old space through degree eight. On either axis $h\ne0$ over a
general target by [the axis lemma](SIX-ENDS.md#1-two-axes-on-which-the-prefix-determinant-cannot-change-sign).
Changing basis gives the equivalent equations
$$
\begin{aligned}
 G&=T+gH+E_0+bLX,\qquad W\in\langle T,H,E\rangle,\\
 F&=(T+pH+qL+lS+mX)(H+sL+cS+jX)+wT+w_HH+E_1+aH_oX,\\
 Y&=FG+W ,
\end{aligned}
$$
where $E_0\in E$ and $E_1\in E^+$ are arbitrary. In particular it is
the **original** $H_o$ that multiplies $aX$.

Use high coordinates and a low triple $(f_6,f_5,f_3)=f$ as follows,
with $E_2\in E^+$,
$$
\begin{aligned}
 F={}&H^2(L+P)+H\big((2A+x)LS+(2B+y)LX+(C-sh)X^3\\
 &\hspace{35mm}+Q_4L+Q_2S+Q_1X+Q_0\big)\\
 &+(sC+A(y+B)+B(x+A))LX^3+f_6 LS+f_5 LX+f_3X^3+E_2 .             \tag{1}
\end{aligned}
$$
After removing $H^2L$ the displayed directions have distinct leading
degrees $16,14,13,11,12,10,9,8,7,6,5,3,4,2,1$.
Define
$$
\begin{aligned}
 p&=P-s,\qquad c=Us+x+A,\qquad j=Vs+y+B,\\
 l&=Q_2-pc-s(t+A),\qquad m_0=Q_1-pj-s(n+B),\\
 w_0&=Q_4-ps-sr,\qquad Z_5=Cc-sAh,\qquad D=x+A,\\
 E_6'&=B(y+B)+srA+sl+A w_0-AD(U+d),\\
 E_5'&=srB+Z_5+s m_0+B w_0-AD(V+e),\\
 E_3'&=s(tB+nA)-d Z_5+lj+m_0c+C w_0-hAD .
\end{aligned}
$$
Use $E'=(E_6',E_5',E_3')$, $\Delta=\lambda-s$ and $R=f-E'$.
The three remaining equations are
$$
              R=q(x,y,-sh-C)+a(0,\Delta,U\Delta-x).                \tag{2}
$$
For $h\ne0$ the last entry $-sh-C$ in the first column is $h\Delta$.
For recovery use $m=m_0-a,\ w=w_0-q,\ w_H=Q_0-AD-qs$.
The difference in $E^+$ is absorbed by $E_1$.

For a check of (1)–(2), expand $Z(sL+cS+jX)$ by using the identity
for $L^2$ in $sAL^2S+sBL^2X$. This gives $sA HS+sB HX$,
the $LX^3$ term in (1), $AD\,LX^4$, and terms of degree at most
six. Replace $LX^4$ by $L^2-dLS-eLX$. Also
$H_oX\equiv HX+\lambda LX+(A+U\lambda)X^3\bmod E$.
Collecting the three low rows gives (2). The
[symbolic check](bounded_readout_check.py) includes the full
expansion in ordinary coefficients.

## 2. What a bounded readout controls

If $W$ is bounded then $F,G$ are bounded by the root bound for the
monic product $Y-W$. The entries $G_{10}=u+d$ and $G_9=v+e$ together
with $3u+2d=\alpha=Y_{30}$ and $3v+2e=\gamma=Y_{29}$ bound $u,v,d,e$.
Next $G_7=z+ue+vd$ bounds $z$, and $G_8=ud+g$ bounds $g$.
Thus $A,B+b,C$ are bounded, by reduction modulo $E$. On $b=0$
this already bounds the whole reduced prefix.

On $a=0$ we claim that **$b$ must be bounded too**, even on approach
to $h=0$. Suppose $|B|\to\infty$. Reading (1) in descending order
bounds $P,D,J=y+2B,Q_4,Q_2,Q_1,Q_0,sh$ and all three $f_i$.
In particular $j=Vs-B+J$ and
$$
 l=Us^2+O(1+|s|),\qquad m_0=Vs^2-2Bs+O(1+|s|+|B|).
$$
The second and first rows of (2) respectively imply
$$
 \begin{aligned}
 (2B-J)q&=Vs^3-Bs^2+O(1+s^2+|sB|+|B|),\\
 q&=O(1+s^2+|s|^3/|B|),\\
 B^2&=Us^3+(D-A)q+O(1+s^2+|B|).
 \end{aligned}
$$
Thus $|s|\to\infty$, so $h\to0$. By the head equation
$24h=15UV+\alpha\gamma+8\chi$ with
$\chi=Y_{27}-\alpha\gamma$, both $U,V$ stay away from zero over the
open set $\alpha\gamma+8\chi\ne0$.
The last bound first gives $B^2=O(|s|^3)$ and then
$B^2=Us^3+o(|s|^3)$. Hence $|B|\asymp |s|^{3/2}$ and $q=O(s^2)$.
But
$$
             lj+m_0 c=2UV s^3-3Us^2B+O(1+s^2+|sB|+|B|).
$$
All other terms in the third row are $O(|s|^3)$, including
$(-sh-C)q$. This contradicts boundedness of $f_3$. The same
proof is uniform over compact subsets of that open set.

Consequently on either axis the reduced quantities
$$
       u,v,d,e,h,A,B,C,\quad sh,\ sC,\quad P,x,y,Q_4,Q_2,Q_1,Q_0,
             \quad f,\ E_2,\quad g,\ E_0,\ b,\quad W
$$
are bounded, including the coordinates of $W$ in its triangular
basis. Each has a finite limit on a semialgebraic half-branch.
All possible escapes are accounted for by $s,q,a$ and recovery of
$\lambda=-C/h$.

## 3. Finite $s$

The finite lists below are obtained by using (1), the corresponding
rule for $f$, and the equations for $G,W,Y$. Use $u,v,d,e,h,A,B,C$
as the eight prefix parameters and set $z=h+ue+vd-2de$.
At finite $s$ start with $P,x,y,s,Q_4,Q_2,Q_1,Q_0,E_2$ (eleven
entries) in addition to the prefix. The remaining free entries for
$G,W$ number twelve on $a=0$ and eleven on $b=0$.
References to genericity in the case analysis are justified by
the independent parameter counts in §5.

### The axis $a=0$

For $h\ne0$ at the limit, escape requires $q$ unbounded, hence
$x=y=0,\ C=-sh$ at the limit. This is **X1** with all three
entries of $f$ free. Take $\epsilon=1/q$ and set
$$
      x=\epsilon R_6,\quad y=\epsilon R_5,\quad
      C=-sh-\epsilon R_3 .
$$
The $R$ here may be used as the three free entries instead of $f$
since $E'$ is independent of $f$. This is an exact smooth parametrization
through $\epsilon=0$.

If $h=0$ and $C\ne0$ at the limit, $q$ stays bounded by the last
row of (2). This is **X2** with $q$ free and $f=E'+q(x,y,-sh-C)$.
Use $h$ itself as curve parameter. When both $h,C$ tend to zero
and $q$ is bounded, the two conditions on the prefix leave at most
30 dimensions. When $q$ is unbounded we also need $x=y=0$ and
can free the three entries of $f$ in lieu of $q$, still at most 30.

### The axis $b=0$

First suppose $h\ne0$ at the limit. The two-column matrix in (2)
must lose rank. Its two possibilities are
$$
        x=\Delta=0\quad\text{or}\quad
        x=0,\ \Delta\ne0,\ Uy=h\Delta .
$$
In both we may take $R_6\ne0,\ U y\ne0$. Use the three free
entries $R$ and $\epsilon=1/q$, so $x=\epsilon R_6$.

In **Y2**, the first possibility, $C=-sh$. Write
$\Delta=\epsilon L_0$. The remaining equation is
$$
 h\epsilon L_0^2+(UL_0-R_6)(\epsilon R_5-y)-\epsilon L_0 R_3=0 .
$$
Indeed elimination of $a$ gives
$h\Delta^2+(U\Delta-\epsilon R_6)(\epsilon R_5-y)
-\epsilon\Delta R_3=0$. Its root at $\Delta=0$ is simple when
$\epsilon=0$. Thus $L_0$ is finite with limit $R_6/U$, and
$\epsilon^2 a=(\epsilon R_5-y)/L_0$ has nonzero limit.

In **Y3**, the second possibility, $C=-sh-Uy$. The same eliminated
equation has the other simple root $\Delta=Uy/h$.
Now $\epsilon a=(\epsilon R_5-y)/\Delta$ has nonzero limit.
In either reconstruction $C=-h(s+\Delta)$ away from the limit.

For $h\to0$ and $C$ tending to a nonzero value use $a=h a_0$.
The two columns for $q,a_0$ have limits $(x,y,-C)$ and
$(0,-C,-UC)$. Loss of rank would impose the two extra conditions
$x=0,\ Uy=-C$. Freeing $f$ in lieu of $q,a_0$ adds only one
dimension, so this case is absent. This gives **Y1** using
$h$ as curve parameter, with $q,a_0$ free and limiting $a_0\ne0$.
If both $h,C$ tend to zero, freeing $f$ gives a preliminary
bound of $6+11+3+11=31$. Thus we can exclude $x=0$ and
$U(R_5-yR_6/x)-R_3=0$, the latter after clearing $x$, by one
further condition on these independent limit data. Equation (2)
then fixes $q=R_6/x$ bounded and gives
$$
         x a=U(R_5-yq)-R_3-(sh+C)q .
$$
Hence $a$ has finite nonzero limit and $\Delta=(R_5-yq)/a$
stays bounded. The original $\lambda=s+\Delta$ stays bounded too.
Every coordinate of the original circuit is then bounded. This
cannot be an escaping branch and would in fact give a point on
$b=h=0$, excluded by the axis lemma.

## 4. Infinite $s$

Put $\epsilon=1/s$, $D_h=sh$, $D_c=sC$. Use
$h=\epsilon D_h,\ C=\epsilon D_c$ in (1).
At $\epsilon=0$ take the six prefix entries $u,v,d,e,A,B$ and
the two entries $D_h,D_c$. In place of the eleven finite entries
take the same list without $s$. Allow $f$ to be free.
We have
$$
                \epsilon^3 E'\longrightarrow (U,V,2UV)=B_0,
$$
by the formulas in §1. In fact the left side extends polynomially.
Both $U,V$ are nonzero by the condition on $\alpha\gamma+8\chi$.

For **X3**, multiplying (2) by $\epsilon^3$ shows that
$(x,y,-D_h)$ is proportional to $B_0$. Its vanishing would give
three constraints instead of two and is excluded. Set
$$
              x=\nu U,\qquad y=\nu V,\qquad D_h=-2UV\nu .
$$
Here $\nu\ne0$. Put $Q=\epsilon^3 q$ with limiting value $-1/\nu$.
For fixed $Q$ the three scaled equations have invertible derivative
in $x,y,D_h$ at the limit, since their leading dependence is
$B_0+Q(x,y,-D_h)$. This resolves both signs of $\epsilon$.

For **Y4**, suppose $D_h\ne0$ at the limit.
Then $\epsilon\Delta\to-1$, and the limiting equations for
$Q=\epsilon^3 q,\ D_a=\epsilon^2 a$ are
$$
                  B_0+Q(x,y,-D_h)-D_a(0,1,U)=0 .
$$
Necessarily $D_h=-Uy-Vx$ by the determinant of the augmented
matrix, even if the two limiting columns are dependent. Now $x=0$
would add another independent condition. With $x\ne0$ the two
scaled coefficients are bounded and converge to
$Q=-U/x,\ D_a=V-Uy/x$. These equations have nonsingular derivative
in $Q,D_a,D_h$ since $x,Q\ne0$. The other entries including $D_c$
are free and $D_a\ne0$ generically.

For **Y5** take $D_h=0$ at the limit. There is no room for another
independent constraint. In particular $D_c x(Uy+Vx)(Uy-Vx)\ne0$.
Use $Q=\epsilon^3 q$ and $D_a=\epsilon^3 a$.
The first row fixes $Q$ with limit $-U/x$. Subtracting $U$
times the second row from the third eliminates $D_a\Delta$ and
fixes $D_a$ with limit $U(Uy+Vx)/x^2$. Hence $\Delta$ has a finite
limit by the second row. The limiting values solve
$$
         B_0+Q(x,y,0)+D_a(0,\Delta,U\Delta-x)=0,\qquad
         \Delta=\frac{x(Uy-Vx)}{U(Uy+Vx)} .
$$
Now use $h=-\epsilon^2 D_c/(1+\epsilon\Delta)$ in the formulas.
The three equations have invertible derivative in $Q,D_a,\Delta$.
In particular the sign of $h$ is the same on both halves while
that of $a$ changes. This case would be lost by presuming in
advance that $sh$ always has nonzero limit.

## 5. Why this is an exhaustive two-sided test

These are the complete dimension counts. The column for the body of
$F$ counts $P,x,y,s,Q_4,Q_2,Q_1,Q_0,E_2$ with imposed conditions,
omitting $s$ at infinity. The column for extras lists independent
additional entries. At infinity $h=C=0$ in the boundary map.

| System | Prefix dimension | Body | Extras | $G,W$ | Determinant mod 65537 |
| --- | ---: | ---: | --- | ---: | ---: |
| X1 | 7 | 9 | $f$ | 12 | 22282 |
| X2 | 7 | 11 | $q$ | 12 | 60491 |
| X3 | 6 | 8 | $\nu,D_c,f$ | 12 | 33016 |
| Y1 | 7 | 11 | $q,a_0$ | 11 | 33208 |
| Y2 | 7 | 10 | $f$ | 11 | 23013 |
| Y3 | 7 | 10 | $f$ | 11 | 46587 |
| Y4 | 6 | 10 | $D_c,f$ | 11 | 49338 |
| Y5 | 6 | 10 | $D_c,f$ | 11 | 653 |

Here and throughout $f$ counts three entries. For example in Y3
the prefix entry $C=-sh-Uy$ is prescribed using the body, and the
remaining prefix entries and body can be chosen freely. Every row
totals 31 independent coordinates, and all boundary expressions for
the target are polynomial in these coordinates. In particular every
extra vanishing discarded above reduces the dimension to at most
30, since it is a nonzero polynomial condition on these free
variables after clearing the indicated nonvanishing denominators.
At a finite rank drop $R_6$ may indeed be assumed nonzero because
$f_6$ is free. Likewise $b$ is free in X1–X3 and $a_0$ in Y1,
so their zeros are excluded.

[The boundary computation](bounded_readout.py) uses $s_0=427$,
updates the state by $s_i=48271s_{i-1}\bmod2147483647$ and takes
the next coordinate to be $s_i\bmod65537$. It differentiates
the full boundary outputs with integer-step Lagrange weights on
$0,\ldots,14$ in each coordinate. To see this bound directly,
$H$ has parameter degree at most two, $T$ at most three,
and $D_h,x,y$ in the infinite charts at most three.
In X2 and Y1 the entries $l,m_0$ have degree at most four
and $w_0$ at most three. The resulting low triple has degree
at most six. In the other charts $f$ is free. Thus $F$ has
degree at most eight, $G$ at most three and $W$ at most four.
The listed nonzero determinants certify dominance in characteristic
zero. The [exact replay](bounded-readout-replay.txt) also checks the
leading scaled equations, their transverse derivatives and both finite
rank-drop equations symbolically.

For a general target each list therefore has only finitely many points,
all regular. All changes between $f$ and $R$ at finite $s$ are
translations at fixed body and prefix. All changes between the
variables in the limiting formulas and the free variables in the
local resolutions are invertible under the stated guards. In the
infinite cases, solve the three scaled equations first by the implicit
function theorem with the indicated nonsingular derivative. In the
finite rank-drop cases use the single simple equation if necessary.
This gives a local target map depending on the 31 entries of the
list and the one local parameter. Its value at parameter zero is the
boundary map. Its derivative in the 31 entries is invertible at
the point over $Y$, so a second application of the implicit function
theorem keeps **the same full target** for all small signed parameter
values.

At nonzero parameter this recovers the original coefficients by (2)
and the prefix change of basis. In the two simple $h$ charts $\lambda$
diverges, in the finite rank-drop charts $q$ diverges, and on the high
charts $s$ diverges. In the last case $s$ is the coefficient in
the reduced octic operand. In X3 and Y4 the original octic is
bounded, while in Y5 the correction $a$ itself diverges. Thus every
listed point gives escaping halves. Conversely the limits and local
parameters were determined from an arbitrary escaping half-branch,
and local uniqueness shows that there are exactly two halves per
point. All exclusions are made on finitely many nondominant images
before the target is fixed.

## 6. The real crossing counts left to determine

Fix one region $\mathcal R_\sigma$ of [SIX-ENDS](SIX-ENDS.md)
and one sign of the nonzero correction on either axis. On that ray
every genuine B program in the region is incident to exactly one
half-arc, since the zero is simple. All other endpoints are at
infinity by the axis lemma. The number of normalized genuine B chart points in this
region is therefore congruent modulo two to the number of escaping
tails on this ray. This is the boundary count for a real
one-manifold after truncation, with no algebraic degree assumption.

Here is a direct formula. For each selected ray and region count
the tails where $W$ is unbounded, including any already known
cylindrical tail. Add the following contributions of the finite
lists, keeping only the stated region and sign.

* On $a=0$ count the points of X2 and X3 having the prescribed
  sign of $b$ and $\sigma U>0$. Each has exactly one half with
  $hh_*<0$. The two X1 halves always contribute zero modulo two.
* On $b=0$ take one half from each Y1 and Y4 point with
  $\sigma U>0$ on the side $hh_*<0$ if its sign of $a$ agrees.
  That sign is the sign of $-h_*a_0$ in Y1 and the sign of
  $V-Uy/x$ in Y4. Count each Y3 and Y5 point with both halves
  in the region once for each choice of sign. In Y5 the sign
  of $h$ is that of $-D_c$. Y2 always contributes zero modulo two.

The certified tail on each such ray has unbounded $W$. Indeed the
head coefficient $u$ is unbounded there, which §2 precludes if $W$
is bounded. The finite boundary lists and the other unbounded
readouts need not be empty. A single odd total would imply an
actual B program, while an even total does not exclude one.
These formulas address neither the two other six-product endings
nor another multiplication budget.
