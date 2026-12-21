# An octic and a formal cube root at the finite-ratio ends of degree 44

The [real cut test](MARK-CUTS-44.md) has to allow escape of
single markings. Here we resolve a source of escape already on the
**weak** surface. In this part of the boundary the two old
coefficients can go to infinity at comparable rates, or the leading
one can dominate. The limiting equations divide into two curves.
On general target data the curves are smooth, can cross only in
ordinary nodes, and the transverse parameter really smooths these
nodes. The limiting pencil always has a product at infinity.
This last fact alone supplies no genuine pair.
[The first-branch calculation](CUBE-FIRST-44.md) separates the
real positions and shows cancellation at every nonzero end level.
On [the second branch](CUBE-HEIGHT-44.md) the corresponding **paired**
height sum on the regular pieces is zero by [the two scales at
infinity](CUBE-CONSTANT-44.md). A cut by the sign of the first square
minimum retains an independent row-19 correction.

Use [MARKED-CURVE](MARKED-CURVE.md) with $Y$ a fixed general monic
centered real target of degree 44. All pre-limit weak solutions have
$$
  Y=F G+w,\quad F,G\in V^2,\quad w\in V,\qquad
       \deg F=24,\quad\deg G=20,
$$
with both factors monic. Here
$$
 \begin{gathered}
 E=\langle 1,X,X^2,X^4\rangle,\quad E_+=\langle X,X^2,X^4\rangle,
 \quad L=X^4+dX^2+eX,\quad T=HL,\quad V=E+\langle H,T\rangle,\\
 H=X^8+uX^6+v_5X^5+H_4 X^4+w_3X^3+H_2X^2+H_1X,\\
 U=u-2d,\quad D=v_5-2e,\quad h=w_3-ue-v_5d+2de,\qquad
 \psi=L+UX^2+DX .
 \end{gathered}
$$
The residue is the coefficient of $X^{-1}$ at infinity, without
a minus sign. Write $[\,]_+$ for the polynomial part including
the constant. $O(X^j)$ is a bound on **degree** at infinity.
We assume $h\ne0$. Write
$$
 \mathcal B=\langle H^2,HX^2,HX,LX^2,LX,X^3\rangle,\qquad
 \mathcal U=(E+\langle H\rangle)^2=V\oplus\mathcal B .
$$
The latter identity follows by expansion, or by
$\mathcal U=\Pi_6\oplus HE\oplus\langle H^2\rangle$.
Its dimensions are $7+4+1=12$. In particular
$$
   \mathcal U=\{Q:\deg Q\le16,\ Q_{15}=0,\
                     [Q/H]_+\in E+\langle H\rangle,\
                     \operatorname{res}(Q/H)=0\}.
$$
For a monic $S\in H+E$, the same description holds with $S$
in place of $H$. The larger space $V^2$ has the direct basis in
[PENCIL-44 §1](PENCIL-44.md).

## 1. Scope and reduced equations

Let the prefix and the two factor classes modulo $V$ stay
bounded, with $h$ bounded away from zero. In this note require
$G_8$ to be unbounded with $|G_0|=O(|G_8|)$, where the subscripts
here denote **ordinary coefficients**. We take subsequences on
which $|G_8|\to\infty$. Below we use bars for the factors with
these large old coefficients removed. This condition does not
restrict the output readout. Constants dominating the octic,
unbounded pencil classes, and singular or unbounded prefixes
need separate analysis. See [LOG-CONE-44](LOG-CONE-44.md) for
a different rate.

For the boundary equations use only $Y_{42},\ldots,Y_{20}$.
Take six real variables
$$
                   d,e,\ R_4,R_2,R_1,R_0 .
$$
The other coefficients of the monic centered octic $R$ are fixed
by
$$
 u=(Y_{42}-3d)/4,\quad v_5=(Y_{41}-3e)/4,\quad
 w_3=uv_5+(Y_{39}-Y_{42}Y_{41}+3de)/4 .
$$
Set
$$
 M=(Y/R)^{1/3},\quad P=[M]_+,\quad W=[P/R]_+=L+c,\quad
 K=P-RW,\qquad Q=(Y-RP^3)/P^2 .
$$
Use the monic Laurent cube root. The logarithmic drops $2,3,5$
give $K=O(X^6)$. In particular $\operatorname{res}(P/R)=0$.
Require the four equations
$$
                    M_{-1}=M_{-2}=M_{-3}=M_{-5}=0 .                 \tag{1}
$$
Then $Q=O(X^4)$ with no cubic term. Put
$$
 \begin{gathered}
 Q^\sharp=[Q]_+-Q_{-1}\psi/h,\quad
 \chi=\operatorname{res}(LK/R),\quad
 J=\operatorname{res}(K^2/R),\quad
 B_*=\operatorname{res}(Q^\sharp K/R).
 \end{gathered}
$$
With one scalar $z$ the only remaining equations are
$$
                       z\chi=0,\qquad 2zJ+B_*=0 .                  \tag{2}
$$
Thus one branch has $z=B_*=0$, the other has $\chi=0$ and
$z=-B_* /(2J)$. On a general target $J$ never vanishes on the
second branch.

**Theorem.** Equations (1),(2) give exactly all weak limits in
the stated regime, including their old shift ratio. More precisely,
use the following reconstruction. Let $a=K_6,\ b=K_5$ and
$r=(K_3-db-ea)/h$. Then
$$
 \begin{aligned}
 H&=R-R_0-r\psi+a X^2+bX,\qquad S=R-2z,\\
 v&=\tfrac12(Q^\sharp-z^2 L)\pmod{\mathbb R},\qquad v\in E_+,\\
 Z&=zP+v,\quad
 \bar G=SP+Z,\qquad
 \bar F=P^2+[PZ/S]_++A,\qquad A\in E+\langle S\rangle .             \tag{3}
 \end{aligned}
$$
The five coefficients of $A$ are determined uniquely by
$Y-\bar F\bar G=O(X^{19})$. The limiting classes are those
of $\bar F,\bar G$. The ratio of the constant to the octic
coefficient of the original $G$ tends to $S(0)$. Each smooth
point of either curve away from a crossing has a full real
analytic family of nearby weak data, with the entire target
unchanged and either large sign of the octic. At a crossing
there are real approaches of both signs as well.
The limiting first-square polynomial is $\lambda^2$ in the
pencil $\bar F+\lambda\bar G$. The actual first-square minimum
on the surface will be given in (10).

## 2. An exact chart at large octic coefficient

The last two changes of [HIGH-PAIR-44 §§3,6](HIGH-PAIR-44.md)
allow us to write, with $s\to\pm\infty$,
$$
       G=\bar G+sS,\qquad F=\bar F-sP+s^2,\qquad
       S\in H+E,\quad P\in T+\langle H,E\rangle.                    \tag{4}
$$
Here $P=[\bar F S/\bar G]_+$ and $\bar G,\bar F$ are bounded.
For precision, $[F/G]_+=W$ is bounded. Indeed $G_{16}$ is
bounded, and $Y_{40}$ fixes $F_{20}+G_{16}$. The other high
entries of $G$ through 13 are bounded as well. Its twelfth
entry is bounded since $F=[Y/G]_+$ has bounded sixteenth
entry and the latter changes by minus the change at $G_{12}$
with higher entries fixed. This leaves the shifts on $H,E$ to control.

The $T$-cross coefficient of $G$ gives the uniquely determined
constant-free $S^\circ\in H+E_+$ with $G-TS^\circ\in\mathcal U$.
Here $TS^\circ$ includes $TH$ and $T$ times the three low
directions. By HIGH-PAIR-44 (17), $[(F/G)S^\circ]_+\in V$.
These are identities for the weak data, not square conditions.
First take $s=G_8$ and add $G_0/s$ to $S^\circ$ to obtain $S$.
With $\bar G=G-sS$ and $\bar F=[Y/\bar G]_+$, expansion gives
(4) with $P=[Y S/\bar G^2]_+$. Indeed $YS^2/\bar G^3$ is monic
of order zero and all higher corrections have negative order.
Also $[F S/G]_+=P-2s$, so $P\in V$. After removing the two shifts, the only possibly
unbounded entries of $\bar G$ are at $4,2,1$. Changing these three
by $B_0\in E_+$ changes $\bar F$ modulo $V$ by $-LB_0$.
Indeed the negative tail of $Y/\bar G^2$ starts at $-2$,
and the second-order term has negative order.
Multiplication by $L$ on $E_+$, reduced on $6,5,3$ modulo $H,E$,
has determinant $-h$ up to ordering. Since both classes are
bounded, the three entries are bounded as well.
This proves boundedness of $\bar G,\bar F,P$.

We may impose a convenient normalization. Write
$$
 Z=\bar G-SP\in\mathcal U,\quad
 C=S\bar F-P\bar G,\qquad Z=zP+v+B,\quad v\in E_+,\ B\in\mathcal B .
$$
In the last equality the coefficients along $S$ and $1$ have been
removed. To justify this, change $s$ to $s+t$ and $S$ to
$S+\mu$ with $\mu=j/s$. Then $P$ changes to $P+2t+\mu W$,
$\bar G$ to $\bar G-tS-(s+t)\mu$, and $\bar F$ to
$\bar F+tP+t^2+(s+t)\mu W$. Thus $Z$ changes to
$$
             Z-3tS-(s+3t)\mu-\mu(P+SW)-\mu^2 W .
$$
In the new basis $(P+2t+\mu W,S+\mu,E,\mathcal B)$ the $S$
and constant coefficients at $1/s=0$ therefore change by
$-3t$ and $-j-2tz$ respectively. The limiting two equations
are invertible affine equations in $(t,j)$, so bounded adjustments
exist uniquely nearby. This also explains why both old coefficients
cannot just be set to zero independently after choosing the shift.

Conversely use $S\in H+E$, $P\in T+\langle H,E\rangle$,
$Z=zP+v+B$ and
$$
       \bar G=SP+Z,\quad \bar F=P^2+[PZ/S]_++A,\quad A\in\Pi_{11}.
$$
This is exactly the condition $C=O(X^{19})$, hence
$[\bar F S/\bar G]_+=P$. We have $\bar G\in V^2$ and the only
remaining condition for $\bar F\in V^2$ is
$\operatorname{res}(\bar F/H)=0$. In fact $P/S=W+O(X^{-2})$.
In $[PZ/S]_+$ the leading term of $Z$ on $H^2$ contributes
$H^2W$ and an error of degree at most 14. All other terms
have order at most 16 and miss 15. An element of $\Pi_{14}$
is in $V^2$ precisely when it has zero residue after division
by $H$.

Set $\epsilon=1/s$ and $D_0=Y-\bar F\bar G$. The constraints
besides $\bar F\in V^2$ are exactly
$$
 \begin{aligned}
             &D_0=O(X^{19}),\\
             &C=\epsilon D_0 \pmod{\mathcal U},\\
             &Z+\epsilon C=\epsilon^2D_0 \pmod V .                 \tag{5}
 \end{aligned}
$$
In the third line, once the second holds, there are only the six
remaining coordinates of $\mathcal U/V$ to impose. Indeed
$FG=s^3 S+s^2 Z+s C+\bar F\bar G$. Equations (5) give the
actual identity $Y-FG\in V$ whenever $\epsilon\ne0$.
They are analytic through $\epsilon=0$ using the displayed
bases. The coefficient of $G$ at 8 is $s+O(1)$ and its constant
is $s S(0)+O(1)$.

## 3. Reduction on the boundary

At $\epsilon=0$ the last line of (5) gives $B=0$.
The middle line gives exactly
$$
          A\in E+\langle S\rangle,\qquad \operatorname{res}(PZ/S)=0.
                                                                    \tag{6}
$$
Indeed $C/S=A-(PZ/S)_-$, where the subscript denotes the strictly
negative part, and $C\in\mathcal U$ is tested by division by $S$.
The constraint on $\bar F$ now becomes
$$
                        z\operatorname{res}(P^2/(SH))=0.
$$
Here $\operatorname{res}(Pv/(SH))=0$ by centering, and
$A\in E+\langle S\rangle$ has zero residue over $H$.
Write $R=S+2z$ and $W=[P/S]_+=[P/R]_+$. Since $P/H$ is a
quartic $L$ plus a constant and a remainder of the form $E/H$,
$\operatorname{res}(P^2/(SH))=\operatorname{res}(LK/R)=\chi$.

Modulo $O(X^{19})$ the identity $Y=\bar F\bar G$ gives
$$
      Y=RP^3+2P^2v+PZ^2/S + A(SP+Z)+O(X^{19}).                    \tag{7}
$$
The discarded negative part of $PZ/S$ has order at most $-2$
by (6), so multiplication by $\bar G$ is harmless. Upon division
by $P^2$,
$$
       Q=2v+\frac{Z^2}{PS}+\frac{AS}{P}+\frac{AZ}{P^2}
                                                  +O(X^{-5}).       \tag{8}
$$
The right side has order at most four with no third coefficient.
In fact
$$
  M=P\big(1+Q/(RP)\big)^{1/3}
              =P+Q/(3R)+O(X^{-20}).
$$
This gives $P=[M]_+$ and (1). Conversely, once $P=[M]_+$,
(1) is exactly this order and missing-coefficient test on $Q$.
The equations determining $P$ are most conveniently read together
with the prefix.
For fixed $d,e,R$ the three logarithmic rows already hold.
To see the remaining inversion note that
$$
   H=R-R_0-r\psi+aX^2+bX
$$
is exactly the unique constant-free element of $R+E$ with
$P\in HL+\langle R,E\rangle$. Indeed
$H-L\psi$ has degree at most four and cubic coefficient $h$.
Comparing rows $6,5,3$ after cancelling the coefficient of $H$
gives $a,b,r$ of (3). Equivalently this is the invertible
multiplication by $L$ modulo $E+\langle H\rangle$ of
[HIGH-PAIR-44 §1](HIGH-PAIR-44.md). This also proves the
required invertibility at the level of differentials.

In (8) write $A=\alpha S+E'$, $E'\in E$.
The only contribution at $-1$ is $\alpha h$ from $AS/P$.
Indeed $S^2/P=S/W+O(X^{-2})$ and
$[S/W]_{>0}=\psi$, $\operatorname{res}(S/W)=h$.
The $v$ terms in $Z^2/(PS)$ other than $z^2 P/S$ are of
order at most $-4$, and $AZ/P^2$ has order at most $-4$.
Consequently $\alpha=Q_{-1}/h$, and the three positive
coefficients in (8) now give (3) for $v$. Rows
$0,-2,-3,-4$ give the coefficients of $E'$ in order
$4,2,1,0$ with diagonal one. These are the final four equations
through degree 20, including all effects at $-4$.

Finally
$$
 \operatorname{res}(P^2/S)=J+4z\chi,\qquad
 \operatorname{res}(Pv/S)=\operatorname{res}(Kv/R).
$$
For the first identity expand $(K+2zW)^2/S$ inside the
residue. The denominator change on $K^2$ is invisible by degree
and $W^2/S$ has order zero with missing $-1$. Using $z\chi=0$,
the last condition of (6) now gives exactly the second equation
in (2). Every elimination used a unit pivot or an invertible
change of equations. This proves the reduction in both directions.

## 4. Genericity, real lifting and ordinary nodes

The auxiliary equations have no hidden high-dimensional components
for a general target. Here are the details. Start on $h\ne0$,
using the six variables of §1. The four rows of (1) have independent
triangular pivots $1/3$ from $Y_{31},Y_{30},Y_{29},Y_{27}$.
At fixed $R,d,e$ and fixed top three logarithmic rows, the
coefficients of $P$ at $10,9,7$ are set. Its other eight lower
coefficients $8,6,5,4,3,2,1,0$ vary freely via $Y_{40}$ and the
corresponding lower rows through 32, recalculating the four
eliminated labels if necessary. Thus $a,b,r$ are independent, as
are $K_2,K_1$. The four rows $Q_4,Q_2,Q_1,Q_{-1}$ are free via
$Y_{28},Y_{26},Y_{25},Y_{23}$, again allowing the triangular
adjustments. Write
$$
      Q^\sharp=tL+xX^2+yX\bmod\mathbb R .
$$
Then
$$
          \chi=r h-Da-Ub,\qquad B_*=t\chi+xb+ya .
$$
These follow from $K=O(X^6)$ and the formula for $r$. The case
$a=b=r=0$ is absent since with (1) this imposes seven independent
conditions on the six variables even before $z$ is introduced.
If $a=b=0,\ r\ne0$ the first branch imposes $t=0$ and the second
is impossible. The same dimension count excludes that case.

It follows that $\chi$ and $B_*$ have independent pivots, using
$r$ and $x$ or $y$. With them fixed, $J$ has a free slope $2b$
or $2a$ in $K_2,K_1$. Thus (1) with $\chi=B_*=J=0$ is absent
over a general target. The two branch incidences are smooth
and their simultaneous equations are transverse on the full
parameter space. Generic smoothness gives smooth fibers or empty
fibers and transverse intersections for general targets. Here
the first branch uses (1), $B_*=0$ in the six variables with
$z=0$. The second uses (1), $\chi=0$, then fixes $z$ by (2).
A joint point has $\chi=B_*=0$, $J\ne0$. The first-order
statements also follow by applying Sard and semialgebraicity to
the relevant projections. The curve intersections are finite.

Away from a joint point all the equations at $\epsilon=0$
have full rank with the expected one-dimensional fiber.
The analytic implicit function theorem in (5) therefore gives
both signs of $\epsilon$ and a free curve parameter. These are
solutions of the complete weak problem including every low
coefficient of $Y$.

At a joint point solve all the equations but
$\operatorname{res}(\bar F/H)=0$ locally with coordinates
$z,\chi,\epsilon$. This is possible by the independent pivots
and transversality above. For the unsolved equation use the
independent splitting $Z=zP+v+B$ and the last two lines of (5).
Since $\operatorname{res}(P^2/H)=0$,
$$
  \operatorname{res}(\bar F/H)
       = z\chi+\operatorname{res}(P B/(SH))
                          +\epsilon\operatorname{res}(D_0/(SH)).
                                                                    \tag{9}
$$
Indeed $C-\epsilon D_0\in\mathcal U$ and
$\operatorname{res}(\mathcal U/(SH))=0$ by the missing
fifteenth slot. In the nearby coordinates $\chi$ here is
$\operatorname{res}(LP/S)$, extending the same function on the
boundary. By the last equation of (5) $B=O(\epsilon)$ and
$B/\epsilon$ at zero is just the negative $\mathcal B$
component of $C$. Its value uses only the data through 20.
The coefficient of $\epsilon$ on the right of (9) therefore
has slope one in $Y_{15}$, which has not been used in computing
any of the finitely many joint points. This coefficient is
nonzero simultaneously at all of them for a general target.
The resulting surface is smooth and $\epsilon$ is $z\chi$
times an analytic unit. Real points with either sign approach
the node.

On the boundary the $H$ coordinate of $P$ is $r+c$, and $\bar G$
has class $PS$. In $\bar F-P^2$ the only change in the cross
coefficient is $zL$ and there is no extra $H^2$ term once the
cross term $zPL$ is removed. This follows from $[P^2/S]_+=PW+[PK/S]_+$ and the last term has degree at most 10.
Consequently the first square is $\lambda^2$ in the basis using
$P$ as the representative of $T$. The same follows from
[HIGH-PAIR-44 (18)](HIGH-PAIR-44.md). The exact formula on
the nearby surface is
$$
     \delta=-4\epsilon\, [X^{19}]D_0/h .                           \tag{10}
$$
Indeed the monic octic of that identity is $S$ up to a constant.
Adding the constant does not affect its pairing with the quotient,
since $F/G$ has no residue. The old shifts in (4) change the
polynomial part of $(F/G)S$ but not its residue, by the
missing next coefficients. Finally
$\operatorname{res}((\bar F/\bar G)S)=C_{19}$, and
$C_{19}=\epsilon (D_0)_{19}$ by (5).
This completes the proof of the theorem.

## 5. A variational reading and which targets are still missing

There is a short way to locate the surface of (1). At fixed
$d,e$ take the polynomial in four real variables
$$
       \Phi(R)=\operatorname{res}(Y^{1/3}R^{2/3}).
$$
Only the Laurent expansion at infinity is used. Its four
stationary equations are exactly (1), since
$d\Phi(\zeta)=\tfrac23\operatorname{res}(M\zeta)$ for $\zeta\in E$.
At such a point
$$
 \begin{aligned}
 \chi&=-\tfrac92 d^2\Phi(1,L),\\
 J&=-\tfrac32\,\partial_{R_0}\operatorname{res}(M^2),\\
 B_*&=\tfrac32\operatorname{res}\left((M-R(W+r))^2\right) .
 \end{aligned}
$$
For the first two formulas differentiate and use
$M-P=O(X^{-4})$ with no $-5$ slot. For the third,
$\operatorname{res}(\psi K/R)=rh$ and
$Q=3R(M-P)+O(X^{-12})$, hence
$B_*=3\operatorname{res}((K-rR)(M-P))$.
Squaring gives the identity.

In particular this boundary calculation involves four stationary
equations and **one more constraint** on the six head variables.
It does not infer two real product positions from a critical
point. The [exact rational examples](check_cube_ends.py)
test both branches and their joint point, including an independent
Laurent reconstruction, a full high-parameter rank check and the
unit translation used in (4). See the [replay](cube-ends-replay.txt).
In particular both branches and their nodes really occur over
real open sets of high data. The script parameterizes the incidence
directly by (6), varying $H,L,S,P,A$ and $t,x$ in
$v=tL+xX^2+yX$. Use $a\ne0$ to solve for $y$ by (6).
On branch I take $z=0$ and vary $r$, on branch II impose
$r=(Da+Ub)/h$ and vary $z$. At the node impose both conditions.
Output rows 20 through 42 of $\bar F\bar G$. The three rational
examples give rank 23, with nonzero minors $37625,7598,105$
respectively modulo 65521. Each column is evaluated by a difference
with step equal to that prime, dividing exactly before reduction.
The denominators are units, so these are derivative columns.
At the node $J=266/5\ne0$. The ordinary implicit function theorem
and the generic qualifications in §4 give the real assertion.
This concerns real weak ends, without a claim of two different
real markings there. All generic and limiting arguments are classical.
