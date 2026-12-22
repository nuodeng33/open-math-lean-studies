# A dominant degree-twelve readout cannot bound a cubic gap at 44

Use the centered monic real seven-product region of
[WALL-FIELDS-44](WALL-FIELDS-44.md). Consider a smooth separating
boundary patch transverse to the cubic. At a general point of the
patch, take any ordinary approaching sequence with bounded $H,L$,
writing
$$
  Y=FG+W,\qquad W\in V=\langle1,X,X^2,L,H,HL\rangle ,
   \qquad \deg F=24,\quad \deg G=20 .
$$
This is the identity after absorption of the last two readouts
into the constants of the factors. The four free rows of $Y$
can be fixed to zero. We use any coefficient norm.

**Theorem.** If $\|W\|\to\infty$ then $W_{12}=o(\|W\|)$.
There is no boundedness hypothesis on $F,G$, even modulo the
old space. No lower bound on the prefix residue is needed.

The first part of the proof forces the 32 escaping roots into two
sets of sixteen. The second uses all possible limiting scales for
the two positions on that specific pencil. In the exceptional scale
where first derivatives at infinity are dependent, two positions
are excluded by a scalar monotonicity argument. The proof makes
no estimate on the number of inverse points near the other readout
directions.

Use $L=X^4+lX^2+mX$, $H$ centered monic of degree eight, with
$H_0=0$, and $T=HL$. Set
$$
 u=H_6-2l,\quad v=H_5-2m,\quad
 h=H_3-mH_6-lH_5+2lm,\quad j=uv-2h .
$$
Write $\mathcal A(Q)$ for the three coefficients at drops $2,3,5$
of the formal logarithm after removing the monic leading power.
For centered $Q$ they are $Q_{n-2},Q_{n-3},Q_{n-5}-Q_{n-2}Q_{n-3}$
at degree $n$. Put $D=\mathcal A(H)-2\mathcal A(L)$, so
$$
        D=(u,v,h-um-vl-uv).
$$
By the high relations of [PENCIL-44](PENCIL-44.md) we have
$$
 \mathcal A(F)=2\mathcal A(T),\qquad
 \mathcal A(G)=2\mathcal A(H)+\mathcal A(L),\qquad
 \mathcal A(Y)=4\mathcal A(H)+3\mathcal A(L).
$$
In particular $h-7uv/11=(11Y_{39}-10Y_{42}Y_{41})/44$
has nonzero limit at the general points considered here.
All discarded algebraic conditions in the proof are on the 38
rows $Y_5,\ldots,Y_{42}$ alone, free coordinates on the patch.

## 1. The escaping roots

Suppose to the contrary that, after subsequences, $|W_{12}|\to\infty$
and $\widehat W=W/W_{12}$ is bounded. Pass to converging data
whenever needed. Then $\mathcal A(\widehat W)=\mathcal A(T)$.
Set $q=|W_{12}|^{-1/32}$ temporarily. The outer roots of $Y-W$
are the inverse Laurent branches of
$$
 D_1(X)=(Y/\widehat W)^{1/32}=X+O(X^{-1})
$$
at $Z=\omega/q$ for the 32 distinct $\omega$ with
$\omega^{32}=\operatorname{sgn}(W_{12})$. The inverse at infinity
is analytic uniformly near the limiting coefficients, by the implicit
function theorem at reciprocal argument zero. All other roots stay
bounded, for an unbounded root would have $|X|\sim1/q$ and hence
be among the 32 simple branches. Pass to a fixed assignment of the
branches. Denote the monic bounded-root factors of $F,G$ by $f,g$.
Thus $fg$ has degree twelve and is bounded. In fact
$\widehat W=fg+O(q^{32})$ by taking the remainder of $Y$ modulo $fg$.

On either assigned subset $\Gamma$ of the 32 roots of unity or
their common rotation, the first and second power sums of the
$\omega$ vanish. Indeed the corresponding sums of the actual roots
are bounded by centering and bounded second coefficients. The first
vanishing gives opposite pairs, since $1,\zeta,\ldots,\zeta^{15}$
are rationally independent for a primitive 32nd root $\zeta$.
This follows by applying Eisenstein at 2 after translating $X^{16}+1$
by one. Apply the same argument to the squared opposite pairs
using $X^8+1$. Thus each assignment is a union of four-element
orbits under multiplication by $\sqrt{-1}$.

Here are the two inverse series facts needed below. Write
$X(Z)$ for the inverse of $D_1$. With $\operatorname{res}$ denoting
the coefficient of $X^{-1}$, substitution in a Laurent residue gives
$$
 [Z^{-b}]X(Z)^a=-\frac{a}{b}\operatorname{res}
             \big(X^{a-1}D_1(X)^b\big),\qquad b>0 .                 \tag{1}
$$
Indeed use $X^a D_1^{b-1}D_1'$ and integrate by parts.
For $b=0$ the corresponding expression is
$\operatorname{res}(X^a D_1'/D_1)$.
For $a=1,2,3,5$ the sum of the positive powers of $Z$ vanishes
over any four-element orbit. At $a=5$ the only potentially
surviving fourth power is absent by centering. Thus for an
assignment of size $n$ the log triple of its outer factor tends
to $n(\mathcal A(Y)-\mathcal A(T))/32$, with the log triples on
the right taken at the limit. This follows by multiplying the
power sums by $-1/a$.

For the second fact write $S_b=\sum_{\omega\in\Gamma}\omega^{-b}$.
If its first nonzero positive index is $b$, then the corresponding
outer polynomial divided by its constant term is
$$
                 1-\frac{S_b}{b}q^b[D_1^b]_{>0}+O(q^{b+1}).       \tag{2}
$$
The notation keeps strictly positive powers of $X$. Apply (1)
with $a=-i<0$ to the coefficient of $X^i$ in the logarithm of
the normalized polynomial. Its factor $-1/i$ gives the displayed
coefficient, and exponentiation preserves the first change.
Also the sum of the outer roots is
$-(S_b/b)q^b\operatorname{res}(D_1^b)+O(q^{b+1})$ by (1).
These estimates are uniform for the varying bounded data.

## 2. Forced degrees and a second cancellation

Write $d=\deg f$, so $\deg g=12-d$. Both are multiples of four.
The limiting log triples of the bounded-root factors are
$$
 \mathcal A(f)=2\mathcal A(T)
        -\frac{24-d}{32}\big(3\mathcal A(H)+2\mathcal A(L)\big),
 \qquad
 \mathcal A(g)=\mathcal A(T)-\mathcal A(f).
$$
They are centered in the limit by the same sum of roots. At
$d=0$ this would give $D=0$, and at $d=12$ likewise.
In each remaining case the quartic factor has log triple
$\mathcal A(L)+\theta D$, with $\theta=1/8$ for $f$ at $d=4$
and $\theta=1/2$ for $g$ at $d=8$. A centered quartic satisfies
$\mathcal A_5+\mathcal A_2\mathcal A_3=0$, so
$$
                            h=(1-\theta)uv .
$$
This implies $uvh\ne0$ by the initial high-row exclusion.

Let $n$ be the conormal to the given patch, normalized by
$n(X^3)=1$. As in [OLD-SHIFTS-44](OLD-SHIFTS-44.md),
$n(V)=0$ and $n(QV)=0$ for either limiting bounded-root factor
$Q$. Indeed (2) gives that limit after scaling the original
factor by the reciprocal of its outer constant. Move the other
terminal factor by the same reciprocal times an arbitrary old
vector, then pass to the limit. For the quartic
$Q=L+\theta(u X^2+vX)+\mathrm{const}$ this forces
$n(LX^2)=-\theta v,\ n(LX)=-\theta u$. The equation $n(QL)=0$
then reads $h=2\theta(1-\theta)uv$ by
$L^2+uLX^2+vLX+hX^3\in V$. Thus $d=8$ is necessary, and at
the limit $h=uv/2$.

The two sets now both have 16 outer roots. Suppose first that the
fourth harmonic $S_4$ is nonzero on the $F$ side. All actual
factors have $\operatorname{res}(F/H)=\operatorname{res}(G/H)=0$
by the direct basis of PENCIL-44. The residue of $f/H$ is $f_7$,
the sum of the outer roots of $F$ by centering. Using (2) and
the formula for this sum, the first residue at order $q^4$
would require
$$
              \operatorname{res}(fD_1^4/H)=0
$$
at the limit. Indeed the negative part contributes precisely
$\operatorname{res}(D_1^4)$ since the limiting $f/H$ is centered
of order zero. The series inside the residue is centered of order
four with triple $\mathcal A(L)-D/8$. Its residue for a triple
$\mathcal A(L)+\theta D$ is $\theta(h-(1-\theta)uv)$, nonzero
at $\theta=-1/8$. Consequently $S_4=0$ on each side.
If $S_8\ne0$ on the $G$ side the other residue at order $q^8$
would require $\operatorname{res}(gD_1^8/H)=0$ since $g/H$
has order $-4$. Here the triple is $\mathcal A(L)+D/4$, another
contradiction.

The fourth powers of the 16 assigned roots, one representative
per four-element orbit, now form four out of eight equally spaced
points with both first and second sums zero. They too form a
four-element orbit by the same independence argument. Thus the
original assignments are precisely the two regular 16-gons.
Reality requires $W_{12}>0$, since otherwise their sixteenth
powers are nonreal conjugates and each assignment fails conjugation
invariance.

## 3. The finite list of limiting parameters

Use a signed parameter $s$ with $s^2=W_{12}$, choosing the
sign so the outer constant of $F$ is $s+O(1)$. Indeed on a
regular 16-gon the product of the outer roots divided by its
leading term is $1+O(q^{16})$, by expansion of the logarithm
of $X(Z)/Z$. The two leading constants are opposite.
By (2) the two outer polynomials have the form $s+D',-s+E'$
with $D',E'$ bounded. Use $\epsilon=1/s$ and write exactly
$$
 F=f(s+P+\epsilon R_*),\qquad
 G=g(-s+P-\epsilon R_*),\qquad
  P=(D'+E')/2,\quad 2R_*=D'E'-[Y/(fg)]_+ .
$$
These identities follow from $2R_*=s(D'-E')$ by monic division.
Thus $R_*$ is bounded of degree at most 15. The coefficient
$P_{15}=O(\epsilon^2)$ follows from the centering and
$fg=\widehat W+O(\epsilon^2)$. In the limit $P$ is centered
monic of degree 16 with
$$
 \mathcal A(P)=\tfrac32\mathcal A(H)+\mathcal A(L).
$$
More precisely, for moving entries
$\mathcal A(g)=\mathcal A(H)/2+\epsilon[R_*/P]_{2,3,5}
 +O(\epsilon^2)$, where the brackets take powers $-2,-3,-5$.
This follows by taking the log difference and sum of $D',E'$
at infinity. Also $g_3=\epsilon(R_*)_{15}+O(\epsilon^2)$.
The centered quartic identity with this small cubic term becomes
$\mathcal A_5(g)+\mathcal A_2(g)\mathcal A_3(g)+g_0 g_3
=O(\epsilon^2)$ by expanding the logarithm. Hence
$$
 \lim s j =
 4\big([R_*/P]_{5}+g_2 [R_*/P]_{3}
             +g_1 [R_*/P]_{2}+g_0(R_*)_{15}\big)                  \tag{3}
$$
with limiting data on the right. We will only need the slope
$-2$ of this quantity in $Y_{23}$ when the higher data are fixed.

Here is a list of **seventeen** parameters covering the possible
limits above the top sixteen target coordinates $Y_{42},\ldots,Y_{27}$.
The letter $t$ in the following formulas is a free coefficient.
$$
 \begin{gathered}
 l,m,u,v,c,t,k,d,w,\quad P_{12},P_8,P_6,P_5,P_4,P_2,P_1,P_0,\\
 g=L+\tfrac12(uX^2+vX)+k,\qquad
 H=g^2+cL+utX^2+v(c-t)X-k^2,\\
 f=g(L+d)-u(c-t)X^2-vtX+w .
 \end{gathered}                                                     \tag{4}
$$
Indeed the log triples give $H-g^2\in\langle1,L,X^2,X\rangle$
and $f-gL$ in the same space. Write
$H-g^2=cL+d_2 X^2+d_1 X-k^2$ and
$f-g(L+d)=a_2 X^2+a_1 X+w$. In $fg\in V$ the three nonold
low entries give $a_2=d_2-uc$, $a_1=d_1-vc$,
$vd_2+ud_1=uvc$. This gives (4).

To recover $P$ use
$$
 fP-T^2-[fP-T^2]_{20} TH
               \quad\text{zero at }23,22,21,19,18,17,15.           \tag{5}
$$
Here the subscript 20 means the ordinary coefficient.
These are necessary from the high rows of $F\in V^2$
and determine $P_{15},P_{14},P_{13},P_{11},P_{10},P_9,P_7$
with unit pivots. The residue of $gP/H$ is zero by $G\in V^2$,
determining $P_3$. The high rows through 28 of $Y$ are those
of $fgP^2$ by the degree bound on $R_*$. Finally
$$
 (R_*)_{15}=\operatorname{res}(fP/H)
      =\tfrac12 [P^2-[Y/(fg)]_+]_{15} .
$$
Indeed $s f_7\to-(R_*)_{15}$ and the residue of $F/H$ is zero.
This recovers $Y_{27}$ with nonzero pivot.

The parameters in (4) can be taken as unrestricted for an upper
dimension count. Attach the 22 independent coordinates
$Y_{26},\ldots,Y_5$. Thus any two independent further conditions
in this list of 39, allowing for auxiliary variables, exclude the
corresponding limits above general noncubic rows. All coefficients
used in the next tests are rational in these labels. In particular
(3) uses $2R_*=P^2-[Y/(fg)]_+$ at the limit, confirming the
asserted independent slope.

## 4. The two moving positions

Use the four-entry basis $(H,L,X^2,X)$ and the six lower
classes $(H^2,HX^2,HX,LX^2,LX,X^3)$ modulo $V$.
As in [MARKED-CURVE](MARKED-CURVE.md) write
$$
 \begin{aligned}
 F&\equiv T^2+T P_F+[M],&
 G&\equiv T R+[N],\qquad R=(1,r,\nu_1,\nu_2),\\
 q_0(A,B,C,D')&=(A^2,2AC,2AD',2BC-uB^2,2BD'-vB^2,2CD'-hB^2),\\
 \mathcal S(\lambda)&=q_0(P_F+\lambda R)-4(M+\lambda N)
                         =(p,a,b,c_1,d_1,e_1).
 \end{aligned}
$$
Each actual position has $\mathcal S(\lambda)=q_0(Z)$ for
a real lift $Z$. Here $q_0$ supersedes the root-scale notation.
All entries of $R,N$ have limits, those of
$gP-(R_*)_{15} X^3$ in $G$ since only $g_3$ among the lower
coefficients of $g$ matters. Also $P_F,M_1,M_2,M_3$ have
limits given by $fP$, as their pivots are at least nine.
In one-based indices the remaining entries satisfy
$$
       (M_4,M_5,M_6)=s(-u/2,-v/2,-h)+O(1) .                        \tag{6}
$$
For this bound use the **moving** $u,v,h$.
By the order-$\epsilon$ log estimates of §3,
$f-g L$ lies in the four low old directions up to
$O(\epsilon)$, with the cubic and seventh terms also
$O(\epsilon)$ at the indicated reductions. Thus the class of
$f$ is that of $L^2+(uX^2+vX)L/2$ up to $O(\epsilon)$.
The bases here have uniformly bounded inverses because the
limiting $h\ne0$.

We record two high identities and the independent changes of
the square coefficients.
Write $k_0=(u,v)$ and $A_0=\nu-rk_0$. At the limit,
$$
                 A_0=(u(c-t),vt),\qquad r=-c .                     \tag{7}
$$
Indeed subtract $TH+q H^2$ from $gP$ with $q$ canceling row 16.
In the quotient on division by $H$ write the resulting high
rows as $D_6,D_5,D_3$. By $f=g(L+d)-u(c-t)X^2-vtX+w$ and (5),
rows $10,9,7$ of $fP/H$ after subtracting
$HL^2+[fP-T^2]_{20}HL$ give
$$
 D_6=u(c-t),\quad D_5=vt,\qquad
 D_3=\tfrac12(H_5 D_6+H_6D_5).
$$
For row 7 use that the two drops of $P/H$ are $H_6/2+l,H_5/2+m$.
Removing $T X^2,T X$ instead of $H X^6,H X^5$ changes the third
entry to $D_3-m D_6-lD_5=ch$. The $TL$ pivot is $-h$.
This proves (7). Set $D_0=v(A_0)_1-u(A_0)_2=uv(c-2t)$.

Put $\Psi(\lambda)=v a(\lambda)-u b(\lambda)$. In the limiting
coefficients, the following changes preserve the whole monic
quadratic $p$.

* Increasing $P_2,P_1$ by $x,y$ changes $\Psi$ by
  $-4(vx-uy)$ and changes $N_{4,5,6}$ by
  $(x,y,vx+uy)$. It leaves $P_F,R,N_{1,2,3}$ fixed.
  Indeed multiply $xX^2+yX$ by $f,g$ respectively. In $G$
  the direct last class changes by $(vx+uy)/2$ and the change in
  $(R_*)_{15}=\operatorname{res}(fP/H)$ is $-(vx+uy)/2$.
* Increasing $P_6$ by one changes $P$ by $X^6+g_1 X^3$
  because $P_3$ is adjusted by the residue. Its product with $f$
  differs from $T X^2$ by a polynomial of degree at most twelve
  with row eleven zero, using $f_5+g_1=T_9$. Its product with
  $g$ has leading term $X^{10}$. Thus the linear coefficient
  of $\Psi$ changes by $-2v$, and $p$ stays fixed.

In particular for given values of the other parameters, the
constant and linear terms of $\Psi$ are free by $P_2,P_6$.

## 5. Bounded positions

At a bounded position the last three square entries satisfy
$$
     (c_1,d_1,e_1)=2s(u,v,2h)+O(1),\qquad
                  k_1=2e_1-u d_1-v c_1=O(1)
$$
by (3),(6). Write $Z=(A,B,C,D')$. Necessarily $B\ne0$.
Putting $\rho=B^{-2}>0$, the square equations give
$$
 \begin{aligned}
        &j-k_1\rho+c_1d_1\rho^2=0,\\
        &(a,b)=AB(u+\rho c_1,v+\rho d_1),\qquad p=A^2.
 \end{aligned}                                                     \tag{8}
$$
Since $c_1 d_1/s^2\to4uv\ne0$ and $j=O(1/s)$, the first
equation forces $\rho=O(|s|^{-3/2})$. Thus $AB$ stays bounded,
and at the limiting position
$$
                          p(\lambda)=\Psi(\lambda)=0 .              \tag{9}
$$
A bounded position therefore costs one condition. Two different
limiting positions cost two, as $p$ fixes at most two values and the
two entries of $\Psi$ are free by §4. At a single root discard also
$\Psi'(\lambda)=0$ and $\lim sj=0$. Each adds a condition
by §4 and (3), respectively.

Two positions cannot coalesce there. In (8) write
$T_0=|s|^{3/2}\rho$ and multiply the first equation by $|s|$.
The limiting equation has a nonzero constant, no linear term
and quadratic coefficient $4uv$. There is at most one positive
root and it is simple. Use as second equation
$$
                \Psi-\frac{a\rho(v c_1-u d_1)}{u+\rho c_1}=0 .
$$
It tends with its first derivatives to $\Psi=0$. Both equations
are smooth in $(\lambda,T_0)$ with the coefficients and
$|s|^{-1/2}$ as additional parameters, taking out the indicated
powers of $s$. The first equation at the limit is independent
of $\lambda$ and the second has nonzero $\lambda$ derivative.
This proves local uniqueness by the implicit function theorem,
even if $p$ itself has a double root.

## 6. Unbounded positions

Put $\omega=1/\lambda$. Multiply $\mathcal S$ by $\omega^2$
and $Z$ by $\omega$. The first entry tends to one and the next
two to $2\nu$. Choose positive first entry in the lift, and
recover the last two by division. Write them as $X_0(\omega)$,
a two-vector analytic near zero with $X_0(0)=\nu$.
Denote the second entry of the lift by $r+d'$.
Use $t_0=s\omega^2$. The last three equations are exactly
$$
 \begin{pmatrix}
  2(r+d')X_0(\omega)-(r+d')^2 k_0\\
  2X_{0,1}(\omega)X_{0,2}(\omega)-h(r+d')^2
 \end{pmatrix}
 =
 \begin{pmatrix}2r\nu-r^2k_0\\2\nu_1\nu_2-hr^2\end{pmatrix}
       +\omega B_1+\omega^2 B_2+2t_0\binom{k_0}{2h}.              \tag{10}
$$
Here the vectors $B_1,B_2$ are the coefficients remaining after
subtracting the terms from (6). They are bounded, so we may take
limits of all the coefficients. We keep $t_0$ as an independent
variable in local inverse arguments before restoring its definition.

Both $d'$ and $t_0$ are bounded. Indeed if $|d'|$ tends to
infinity the top two entries give $2t_0/(d')^2\to-1$, whereas
the last gives $4t_0/(d')^2\to-1$. At the limit
$$
      2d' A_0-(d')^2 k_0=2t_0k_0,\qquad
                   -(2r+d')d'=4t_0 .
$$
A nonzero $d'$ requires $D_0=0$, hence $t=c/2$ and
$A_0=(c/2)k_0,\ r=-c$ by (7). Substitution forces $d'=0$
after all. Thus $d',t_0\to0$ in every case.

At the origin write the linearization of the left minus right
side of (10) in the variables $(d',\omega,t_0)$ as
$$
       2A_1 d'+J\omega-2B_0 t_0,\qquad
        A_1=(A_0,-hr),\quad B_0=(u,v,2h).
$$
Under changes $P_2,P_1$ by $x,y$, $J$ changes by
$4(x,y,vx+uy)$, since the other contributions are from
$X_0'(0)$ and the fixed cross coefficients. In particular
this uses the cubic shift in $G$ from §4.

**When $D_0\ne0$.** The two columns $A_1,B_0$ are independent.
Solving two components of (10) for $d',t_0$ gives analytic
functions of $\omega$ vanishing at zero for the moving data.
Thus $t_0/\omega$ is analytic with bounded derivative. Restoring
$s\omega=t_0/\omega$ gives at most one small nonzero $\omega$
by strict monotonicity for large $|s|$. A solution tending to zero
also requires
$$
                       \det(A_1,B_0,J)=0                           \tag{11}
$$
at the limit, by division of the third equation by $\omega$.
This condition is independent of (9). Indeed take $(x,y)=(u,v)$,
which changes neither $p$ nor $\Psi$. Then
$$
             \det(A_1,B_0,(u,v,2uv))=(2uv-2h)D_0\ne0 .
$$
Thus an unbounded and a bounded position together are excluded
by two conditions.

**When $D_0=0$.** We can discard $c=0$ as a second condition,
as well as any simultaneous bounded position by (9).
In this case $A_1=(c/2)B_0$ and we must retain the dependence of
the two columns. Apply $(v,-u)$ to the first two components of
(10) after moving the right side to the left. This gives precisely
$$
                   2d'D_0+\omega J_0(d',\omega)=0                  \tag{12}
$$
with **moving** $D_0$, since the quadratic and $t_0$ terms
vanish. Here $J_0$ is analytic in the variables with bounded
coefficient parameters. Its value at zero is nonzero in the limit,
after discarding another condition via the change $4(vx-uy)$
from $P_2,P_1$. Equations (12) and one component with nonzero
$t_0$ coefficient solve for $\omega,t_0$ as functions of $d'$.
They vanish at zero, and
$$
                 \omega=d' D_0 R_1(d'),\qquad
                 t_0=d'R_2(d')
$$
where $R_1(0)$ stays away from zero by (12) and $R_2(0)\to c/2$
by the linearization. The functions and their derivatives are
uniformly bounded near zero. At a nonzero $\omega$ we have
$d'D_0\ne0$, and
$$
                        sD_0^2 d'=R_2(d')/R_1(d')^2 .
$$
The right side stays away from zero, so $|sD_0^2|\to\infty$.
Strict monotonicity of the difference again permits at most
one nearby solution. This proves the theorem in the remaining
case, since two distinct actual positions are required.

## 7. Checks and scope

The argument is classical. Two arithmetic checks with python-flint
and assertions enabled are included. [outer44.py](outer44.py)
reduces the limiting products by the original monic pivot basis and
verifies (7) and the three parameter variations at 38 rational
shapes. [outer44_check.py](outer44_check.py) independently solves
the outer root equation in power series modulo 65537 and multiplies
the normalized outer factors directly. It checks the moment identities
and (2) for 365 choices. See the [replay](outer44-replay.txt).
The general identities are proved above.

In particular a remaining unbounded approach with bounded prefix
must have limiting projective readout of degree at most eight.
A smaller twelfth coefficient can still affect the roots on
intermediate scales. The theorem does not discard such coefficients.
