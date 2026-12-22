# Why the degree-drop sphere test for B needs odd parity

Use the spaces and sphere of [DROP-FLAG](DROP-FLAG.md) §§1–2, for history B at
$(m,n)=(6,32)$. Thus $k=8$, $d=25$. Write $E_0=\Pi_{31}$ and
$D=\Omega_0$. Let $D_B$ denote the generic complex count of B
**readout spaces** containing a general polynomial of degree 32.
Here there is no terminal exchange of equal-degree factors.
The ordinary coordinates recovered below also specify the generic
normalized ordered inverse.

**Result.** If $D_B$ is even, the actual compact family $\Omega$
admits a continuous map into $\operatorname{Gr}_8(E_0)$ restricting
to the identity on $D$. Both sphere tests of DROP-FLAG §2 then
fail, even if all real targets happen to be in the closed image.
If $D_B$ is odd the full real closed image follows directly by
conjugation. Thus proving the filling by topology in B alone
would also have to prove odd parity. We do not determine $D_B$.

The main point is the orientation of one real seam. The two sides
survive as actual limiting spaces, in contrast to the one-sided
end in A. We use the seam only after checking all competing lifts
of that space. All generic rank and dimension assertions below
follow by elimination, with no numerical count of angular points.

## 1. The coordinates on finite programs

Retain the centering as a free parameter and work in the centered
variable. Put $S=X^2,Q=X^4$, $E_+=\langle Q,S,X\rangle$, and
$$
\begin{aligned}
 H&=X^8+hX^6+B X^5+\chi X^3,\\
 T&=X^{12}+d_0X^{10}+f X^9+gX^7+t_6X^6+t_5X^5+t_3X^3,\\
 \delta&=d_0-h,\qquad\epsilon=f-B,\qquad
 g=\chi+h\epsilon+B\delta,\qquad L_0=Q+\delta S+\epsilon X,\\
 V_8&=\langle1,E_+,H\rangle,\qquad V=V_8+\langle T\rangle .
\end{aligned}
$$
Let $V_8^+,V^+$ denote the zero-constant subspaces.
The fifth and sixth products give spaces
$$
\begin{aligned}
 M&=(T+Y)(H+L),\qquad Y=\rho H+\psi,\qquad\psi,L\in E_+,\\
 U&=V+\langle M\rangle,\\
 Z&=(M+u)(T+w),\qquad u\in V^+,\quad w\in V_8^+,\\
                         W&=U+\langle Z\rangle.                     \tag{1}
\end{aligned}
$$
There are $1+8+7+9=25$ parameters. All actual spaces of this
history are included by monic normalization, putting the lower
representatives in echelon form and absorbing constants in old
readouts. The fourth-gate guard is
$$
                 D_0=\chi-h\epsilon-B\delta+2\delta\epsilon .
$$
At $D_0\ne0$ all choices are genuine by the triangular rule of
[J14](../degree32/function-field-abc/J14/README.md). The full polynomial family, including $D_0=0$, therefore
has the same Grassmannian closure as the actual history.
For any finite-pivot space in these coordinates the pivot
filtration recovers $U$ and $V$ and their preceding octic and
quartic spaces. The quartic recovers the centering. In particular
near any point with the indicated pivots their normalized basis
coefficients stay bounded. The full pivot pattern is open in
this closure by the usual ranks of the projections to high rows.

Write $\pi$ for reduction of polynomials of degree at most 8
having row 7 zero modulo $V_8$, in the three remaining rows
$6,5,3$. For any $L'=Q+\alpha S+\beta X$, the columns of the
map $J_{L'}(P)=\pi(L'P)$ on $Q,S,X$ form the matrix
$$
 \begin{pmatrix}
 \alpha-h&1&0\\
 \beta-B&0&1\\
 -\chi&\beta&\alpha
 \end{pmatrix}.
$$
In particular $\det J_{L_0}=-D_0$. Define
$$
      K=\pi((H+L)L_0-T),\qquad
      K_0=Q+(h-\delta)S+(B-\epsilon)X .                             \tag{2}
$$
Here $(H+L)L_0-T$ does have degree at most 8 with row 7 zero.
The three entries of $K$ vary independently with $t_6,t_5,t_3$
when the remaining data are fixed. Also $J_{L_0}K_0=(0,0,-D_0)$.

## 2. A generic single finite sheet, including the fourth-gate divisor

For $D_0\ne0$, the classes of
$$
       T^2,TH,TQ,TS,TX,H^2,HS,HX,QS,QX,X^3                          \tag{3}
$$
are a basis of $V^2/V$ by DROP-FLAG §3. The $TQ,TS,TX$ entries
of $M-TH$ recover $L$. Given $L$, the map
$Y\mapsto(H+L)Y\bmod V$ is injective precisely when $K\ne0$:
the $H$ component is detected by degree 16, the $E_+$ component
modulo $L_0$ by degrees 10 and 9 after removing degree 12, and
the remaining column by $K$. This also proves the local bounds
for the inverse when $D_0 K\ne0$.

The last space itself supplies $Z\bmod U$. Modulo $V^2$,
$Z-MT$ determines $Mw$. For $K\ne0$ this recovers $w$ even
uniformly as $D_0\to0$. In detail, the leading rows first
detect the $H$ coefficient at 28. If $Mw$ is in $V^2$, its
degree-24 coefficient is removed by $T^2$. Rows 22 and 21 then
force $w$ to be proportional to $L_0$. In
$$
 M L_0-T^2=T Y+T R+Y R,\qquad R=(H+L)L_0-T,
$$
the three rows $18,17,15$ after removing the degree-20 product
$TH$ detect $\pi R$ triangularly. Indeed $T\pi R$ contributes
these entries with unit pivots and $YR$ has degree at most 16
with zero at 15. No lower row is used in this argument.
Only the tests at $28,22,21,18,17,15$ with the indicated high
eliminations are needed. They remain continuous at $D_0=0$,
as they never divide by $D_0$.

For $D_0\ne0$ we now recover $u$ from $u(T+w)\bmod U$ unless
$w=Y$. A kernel vector would have to be proportional to $H+L$
by the first five entries of (3). The remaining test is
$(H+L)(w-Y)\in V$, which forces $w=Y$ by the preceding
injectivity. At $D_0=0$, $K\ne0$, this last linear recovery of
$u$ is still injective generically. For example take $w-Y$ a
nonzero element of $E_+$. A kernel vector must have zero $T$
coefficient and be of the form $b(H+L)+P$ with $P\in E_+$.
Then
$$
        P(T+w)+b(H+L)(w-Y)\in V
$$
forces $P=0$ by degrees 16, 14 and 13, and $b=0$ by the same
injectivity. This is a witness at every such earlier choice.

We detail the recovery of $M$ at $D_0=0$, to justify passage
between the two signs of this coordinate. The high three entries
at 16, 14 and 13 of $M-TH$ determine $L'=L+\rho K_0$. Indeed
$$
     M=TH+T L'+\rho(H^2-TK_0)+H W'+\psi L,\qquad
                             W'=\psi+\rho L .
$$
In $H^2-TK_0$ the three indicated entries vanish and row 11
after removal of row 12 is $D_0$. Write
$$
             W'=W_0+\rho W_1+cL_0,\qquad W_0,W_1\in\langle S,X\rangle .
$$
The reduced entries at 10 and 9 determine $W_0$ after accounting
for the fixed linear dependence $W_1$ coming from $H^2-TK_0$.
The two entries of $W_0$ are independent variables. These
statements hold before setting $D_0=0$.

In the residual three rows of $M\bmod V$, the term with $c$ is
$cK$. The other terms are a polynomial of degree at most three
in $\rho$. The cubic coefficient is $-\pi(K_0^2)$, and the
linear coefficient contains $-J_{K_0}W_0$ with no other
dependence on $W_0$. This follows by inserting
$\psi=W_0+\rho(W_1-L')+\rho^2K_0+cL_0$ in $\psi L$.
At $D_0=0$, $K$ is independent of $\rho$. We may require that
$K$ not lie in the plane $J_{K_0}\langle S,X\rangle$, and that
its first two entries not be proportional to
$(h-2\delta,B-2\epsilon)\ne0$. Both are generic by the
free lower coefficients of $T$. After quotienting by $K$,
the residual is a parametrized plane cubic with *arbitrary
linear coefficient*. Thus for a general point of this divisor
the parameter $\rho$ is uniquely and immersively determined.
Indeed for two distinct parameters their divided difference
would fix both components of the linear coefficient. Allowing
the second parameter adds only one dimension. Vanishing of
the derivative likewise fixes the two entries. With $\rho$
recovered, $c$ is unique as well.

This calculation also excludes unbounded alternative inputs
there. In a sequence approaching this general point, the
quantity $\rho D_0$ is bounded by row 11. Therefore $K$
stays bounded since its change from replacing $L'$ by $L$
is just $\rho D_0$ in the last slot. Its first two entries
stay away from zero as a pair. If $|\rho|\to\infty$, divide
the last three equations by $\rho^3$. The first two rows
would force the first two entries of $K$ to be proportional
to those of $\pi(K_0^2)$, namely $(h-2\delta,B-2\epsilon)$,
a contradiction. Then $c$ is bounded too. The later linear
recoveries are already uniform as above.

It follows that a connected open smooth 25-dimensional piece
of $\Omega\setminus D$ contains a dense finite parametrized
locus whose source complement has codimension at least two.
Indeed away from $D_0=0$ only $K=0$ or $w=Y$ is lost in
these tests. On $D_0=0$ only proper lower-dimensional
conditions there were removed. One may remove their
semialgebraic closures. The complement of a closed set of
codimension at least two in real affine space is path connected.
At retained points the inverse is unique and immersive, and
the boundedness tests exclude other approaches from infinity.
Thus the image is locally open in $\Omega$ there, by the
constant rank theorem and the sequence test. Its complement
in the compact family has dimension at most 24.

## 3. A smooth orientation-reversing seam

Fix $D_0\ne0$. Then $L\mapsto K$ is an affine isomorphism onto
$\langle X^6,X^5,X^3\rangle$. Denote its zero by $L_*$. Put
$$
 \psi=c L_0+\psi_0,\quad \psi_0\in\langle S,X\rangle,\quad
             c=1/\tau,\qquad K=\tau v .
$$
These coordinates give the analytic formula modulo $V$
$$
       M=(T+\rho H+\psi_0)(H+L)+v ,\qquad L=L_*+\tau J_{L_0}^{-1}v .
                                                                    \tag{4}
$$
At $\tau=0$ this is a genuine limit of true spaces from **both**
signs. One must use the displayed representative of $M$ also in
the last product. At $\tau\ne0$ it differs from the literal
fifth product by a member of $V$. This only translates $u$,
with the constant absorbed in the readout. The transformation
in the $u$ variables has identity diagonal block.

At $\tau=0,v\ne0$ all the coordinates of the fifth space are
locally recovered. The coefficients of $M$ in (3) give $L,\rho$
and $\psi_0$ by the same high eliminations at $TQ,TS,TX,H^2$
and $HS,HX$ as before. The low residual is exactly $v$.
Finally $\tau$ is obtained from $K=\tau v$. This also proves that
every nearby true choice must be in this chart. Indeed for the
ordinary parameters the same recovered residual is $cK$, and
it tends to a nonzero $v$ while $K$ tends to zero.

The last recovery of $w$ also remains immersive at a general
point of this seam. The high tests of §2 still leave only
$L_0$ to check. But
$$
                 M L_0\equiv v L_0\bmod V^2
$$
because $(H+L_*)L_0-T\in V_8$. The right side is nonzero in
this quotient for a general $v$: for $v=X^3$ it has leading
degree seven, which is absent in $V^2$. In (3) the first five
entries of $M$ are still those of $TH+TL_*$. Thus a kernel
of the last linear recovery of $u$ would require
$$
              (H+L_*)(w-\rho H-\psi_0)\equiv v\bmod V .
$$
The left side can have no nonzero pure residual in the three
low entries. Indeed the argument at (2) first forces the
coefficient of $H$ in the multiplier to be zero, then forces
the multiplier to be a multiple of $L_0$, whose residual is zero.
So this kernel is impossible. The two linear recoveries at
the seam stay bounded for all approaching spaces, and work in
both directions. This proves that we have found a smooth
neighborhood of the full compactified family inside $\Omega\setminus D$,
including its central slice. No additional real branches have
been discarded there.

The coordinate change $(\tau,v)\mapsto(c,K)$ has determinant
$-\tau^{3-2}=-\tau$. Every other change has the same sign on
both sides, by the invertible affine shifts described above.
Hence the orientations of the connected finite smooth locus
induced by its affine parameters match the seam chart on one
side and disagree on the other. Join the two sides along a path
in that finite locus, using §2, and return through (4). This
gives an orientation-reversing loop in the smooth part of
$\Omega\setminus D$. In contrast the tautological 8-plane,
and thus its orthogonal complement $Q_*$, have a continuous
orientation along the entire loop: use the ordered monic
echelon basis of the fixed pivot list. The loop stays at the
ordinary pivots even on the added slice.

## 4. The only possible obstruction in top dimension

Take relative cohomology with coefficients in the orientation
system of $Q_*$. We need only the bound
$$
                H^{25}(\Omega,D;\mathbb Z_{\det Q_*})
                           \text{ is a quotient of }\mathbb Z/2 . \tag{6}
$$
Indeed triangulate the compact semialgebraic pair compatibly with
the complement of the smooth open part used above. There are no
top simplices in that complement. In the top relative cochain
cokernel, the oriented generators of any two adjacent open top
simplices across a regular interior face agree up to sign by
the coboundary of that face with the local coefficients.
A path in the connected smooth part may be perturbed to cross
only such faces and to avoid the codimension-two skeleton.
Consequently one generator suffices. The loop of §3 identifies
that generator with its own negative. Further identifications
elsewhere cannot enlarge the group.

For a general ordinary real $p$ of degree 32 and positive leading
coefficient, consider its orthogonal projection to $Q_*$ as a
section. On $D$ it has positive dot product with $X^{32}$ and
can thus be normalized and homotoped to the constant unit section
there. For general $p$ the zeros lie in the connected smooth part
above and are transverse. To justify both statements, every
lower-dimensional subset of the spaces contributes at most
$24+8=32$ dimensions of ordinary outputs. On the smooth part,
the incidence of a space and its vector is its tautological bundle.
Transversality of the zero is equivalent to invertibility of the
evaluation differential on that bundle. This holds generically by
dominance and dimension 33. The same dimension argument works
over the complexes in the generically invertible parameter charts.
One may alternatively apply transversality to the full affine
family of sections, whose values span each fiber. The real
solutions here are actual programs after excluding the proper
guard loci and their images.

Each transverse zero contributes a local generator to the top
obstruction for extending $X^{32}$ over the pair. This follows
by normalizing the section off disjoint small balls about its
zeros and using the local sphere degrees there. By (6) their
signs do not matter. The number of real zeros has parity $D_B$,
since the nonreal inverse points pair by conjugation and all
generic real spaces have the unique real coordinates recovered
in §2. The complex count here can equivalently use the finite
normalized B parameters in (1) and the eight readout coefficients:
a general final space has a unique such parameterization and
its echelon basis gives unique readout coefficients.

If $D_B$ is even the obstruction therefore vanishes. It is the
only one by the dimension bound and the 23-connectivity of the
fiber sphere. As in DROP-FLAG §5, any extension to a unit section
avoids $-X^{32}$, so shortest rotations give a continuous map to
$\operatorname{Gr}_8(E_0)$ equal to the identity on $D$, including
its full frame version. This proves the result.
