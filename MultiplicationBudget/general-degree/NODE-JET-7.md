# Recognizing genuine degree-44 solutions at nodes of one plane curve

Work with centered monic $Y$ at seven products. Take the two quartic
coefficients $d,e$ as plane coordinates. Keep one finite product mark,
allowing all other weak data, as in [ONE-ORDER-7 §1](ONE-ORDER-7.md).
Let
$$
                       P(Y,d,e)=0
$$
be the reduced equation of its **complex image closure**. It is normalized
only up to a nonzero constant. This definition uses a single mark and no
pair equations. The results below concern the algebraic test given this
equation, without an estimate that expanding it is computationally cheap.

**Result.** For a general real target, every genuine seven-product
solution gives an ordinary real crossing of $P(Y,\cdot,\cdot)=0$.
Each branch there comes from exactly one unordered mark. There are
no other local branches, including ones approached at infinity.
From the quadratic and cubic terms of $P$ in forty target rows,
one can recover the two marks separately by linear algebra and monic
division. This gives the finite recognition test of §4 for genuine
solutions, including the real splitting condition on the inputs.

An ordinary crossing of two curves in the plane alone does not assert
that their two weak data agree. For two actual marks at such a crossing
with the guards of §5, a **single** scalar comparison of the recovered
twenties suffices. No continuation between the two points on a weak
fiber is required. The question still open is whether there is a passing
crossing for every general real target.

## 1. The projection and the local branches

Use the following data, with monic polynomials of degrees $8,4,12,24,20$
denoted by $H,L,T,F,G$ respectively:
$$
\begin{gathered}
 E=\langle1,X,X^2,X^4\rangle,\quad L=X^4+dX^2+eX,\quad
 H=X^8+uX^6+vX^5+w_3X^3+b_4X^4+b_2X^2+b_1X,\quad T=HL,\\
 W=E+\langle H\rangle,\qquad V=W+\langle T\rangle,\qquad
 h=w_3-ue-vd+2de\ne0,\\
 G=H^2(L+c)+HA+B,\quad A,B\in\Pi_6,\qquad
 F=(T+U_1)(T+U_2)+\beta G+f,\\
 U_i\in\langle H,X^4,X^2,X\rangle,\quad f,w\in V,\qquad Y=FG+w.
\end{gathered}
$$
Here $\Pi_j$ means polynomials of degree at most $j$. The mark has
position $-\beta$ in $F+\ell G$. The three top identities
$$
 4u+3d=Y_{42},\qquad 4v+3e=Y_{41},\qquad
 4(w_3-uv)-3de=Y_{39}-Y_{42}Y_{41}
$$
fix $u,v,w_3$ given $Y,d,e$. Hence $W$ is known. The ordered source
has dimension 44 and is irreducible. The derivative to $(Y,d)$ is
generically invertible by [ONE-ORDER-7 §2](ONE-ORDER-7.md). Its image
closure in $(Y,d,e)$ is therefore an irreducible hypersurface.

By [SEVEN-FLAG](SEVEN-FLAG.md) and [MARKED-CURVE](MARKED-CURVE.md),
over a general target genuine programs correspond to two distinct finite
marks on one weak datum with real inputs. At any such point the
[uniqueness and stability theorem](MARKED-CONORMAL-7.md) applies over
the complexes. Thus locally in $(Y,d,e)$ the image consists solely
of the two analytic graphs of $e$ over $(Y,d)$. In detail, both
marks have invertible derivative to $(Y,d)$, and the two orders of
each give the same graph. Every sequence of finite marked preimages
over points approaching the crossing stays bounded and limits, on
subsequences, to those same marks. A dense constructible image over
$\mathbb C$ contains a Zariski open subset of its closure, hence is
Euclidean dense there. This excludes extra branches in the closure.
The reduced equation has multiplicity one along each graph.

For fixed $Y$ the two slopes $de/dd$ are different. This follows
from transversality on the weak surface in MARKED-CURVE, since the
weak map to $(d,e)$ is locally invertible there by ONE-ORDER-7 §2.
Thus the plane restriction has an ordinary node with two real
nonvertical tangents. In particular it is isolated in the plane
singular set. More generally the plane singular set is finite for
general $Y$. Over the function field of $Y$ the polynomial is
irreducible and depends on $e$, hence it remains square-free over
the algebraic closure in characteristic zero. The nonzero polynomials
of bounded degree having a repeated factor form a closed condition at
fixed degree, by projectivizing products with a repeated factor.
After deleting a proper exceptional set of $Y$, the plane curve is
therefore reduced and has finite singular set.

## 2. What a single local branch determines

Keep $d,e,u,v,w_3$ fixed and vary the forty output rows
$$
 D=\Pi_{38}+\langle X^{40}\rangle .
$$
The other 39 source parameters give a hypersurface germ in $D$,
since allowing $e$ also to vary in the source makes the derivative
to the forty target rows invertible in the chart of ONE-ORDER-7. Write $k$ for any nonzero normal and
$\mathrm{II}_k$ for the scalar second fundamental form, with
$\mathrm{II}_k(y',y')=k(y'')$ along curves in the germ.
Introduce the known spaces
$$
 C=W^2=\Pi_6+HE+\langle H^2\rangle,\qquad
 J=\Pi_{18}+\langle X^{20},T^2\rangle .
$$
$W^2$ denotes the span of products. Any representative of the known
monic octic modulo $E$ with zero constant gives the same $C,J$.
In particular $T^2$ changes only in degree at most 20 with row 19
zero. We have $\dim C=12,\ \dim J=21,\ JC\subset D$ and
$Z=F+\beta G\in J$.

Vary $G$ by $c'\in C$ keeping all other independent variables fixed.
This is allowed since the $15$ free coefficients in $G$ span
$\Pi_6+H\Pi_6+\langle H^2\rangle$. The output change is exactly
$Zc'+\beta(c')^2$. Thus
$$
 k(ZC)=0,\qquad
 \mathrm{II}_k(Zc',Zc'')=2\beta\, k(c'c'') \quad(c',c''\in C).       \tag{1}
$$
The following ranks hold at both marks of every genuine pair over
a general target, and also at a general single mark.

* The linear map $J\to C^*$ given by the first test has rank 12.
  Write $Z=\sum_{i=1}^9 x_i Z_i$ in its kernel.
* The 78 equations of the second test are linear in the 45 entries
  $x_ix_j$ for $i\le j$ and in $\beta$. Their rank is 45.

The checks in §6 prove the lower bounds at one actual pair. The
second upper bound follows from the nonzero solution. By irreducibility
and the dimensions of the genuine source these open tests hold at all
its inverses over a general target. Equivalently use the ordered pair
chart, where interchanging inputs or positions only changes the local
coordinates or exchanges the two tests. The source of a single mark
contains these examples, so its general point also passes both tests.

To extract $Z$, transport the symmetric matrix of the first 45
entries of a nonzero kernel vector to polynomial coordinates. It is
a scalar multiple of $Z\otimes Z$. Divide the entire vector by
the $(24,24)$ entry of this matrix. The row at degree 24 gives
the monic $Z$ and the last entry gives $\beta$. Then
$$
                    Y=(Z-\beta G)G+w
$$
determines $G_{19},\ldots,G_0$ by rows 43 down to 24 successively.
The pivot is one from $Z_{24}$ and the term $\beta G^2$ uses only
previously determined coefficients in each row. Recover $F=Z-\beta G$
and $w=Y-FG$.

If $w_{12}\ne0$, then $V=W+\langle w\rangle$. Recover $H$ from
$HL\bmod W=w/w_{12}\bmod W$ by the three-by-three matrix of determinant
$-h$ in MARKED-CONORMAL-7. Finally use
[the square test](MARKED-CURVE.md) at $-\beta$. Generically, the
first three square entries determine the $H,X^2,X$ coefficients
of the input difference up to simultaneous sign. With these fixed,
the last entry determines the square of the $L$ coefficient, and
the fourth entry determines that coefficient linearly when the
$X^2$ coefficient is nonzero. These guards hold on the ordinary
locus of [POSITION-COUNTS](POSITION-COUNTS.md). This reconstructs
the unordered mark. A real lift there requires a positive first
square entry.

This also proves that the general single-mark projection is birational
after quotient by the input exchange. At a general smooth point of its
image the normal and second form follow rationally from $P$ by implicit
differentiation. The operations above are rational on pivot opens, and
the input difference is used only up to simultaneous sign. In coordinates
$(a,b,c,d')$ as in MARKED-CURVE, the first three entries of the square
give $a^2,ac,ad'$, hence $cd'$. The sixth gives $b^2$, the fourth
gives $bc$, and then $ab=(a^2)(bc)/(ac)$. This determines the full
symmetric tensor of the difference rationally.

## 3. Reading both branch forms from one cubic expansion

At a genuine node restrict $P$ to changes $y\in D$ alone. Write
the terms of degrees two and three as $P_2,P_3$. The two normals
on $D$ are independent by [MARKED-CONORMAL-7](MARKED-CONORMAL-7.md).
Absorb the constant unit into either factor so
$P_2(y)=k_1(y)k_2(y)$. Then
$$
      \mathrm{II}_{k_i}(y,y)=
      -2\,\frac{P_3(y)}{k_j(y)}\quad
      \text{on }\ker k_i,\qquad \{i,j\}=\{1,2\}.                    \tag{2}
$$
The division is polynomial on that hyperplane. Indeed inserting a curve
$sy+s^2z/2+O(s^3)$ on branch $i$ gives
$P_3(y)+k_i(z)k_j(y)/2=0$ for every tangent $y$. Uniqueness holds
by independence. Addition of a multiple of $P_2$ to the cubic from
a change of unit has no effect. Rescaling $k_i$ rescales its second
form by the same number and preserves (1).

## 4. A finite recognition test

For a general centered monic real target, list the real singular
points of the plane curve in §1. Keep ordinary nodes with two
nonvertical real tangents. At each perform the following finite tests.

1. Recover $u,v,w_3$ by the three leading identities and check $h\ne0$.
   Factor the quadratic on $D$ into two independent real linear
   forms and perform (2) on the two kernels. Require exact division.
2. Apply the two rank tests in §2 to each branch. Require the
   transported matrix to have rank one and nonvanishing $(24,24)$
   entry. Extract $Z_i,\beta_i,F_i,G_i,w_i$. Require
   $\beta_1\ne\beta_2$, $G_1=G_2$, and $(w_1)_{12}\ne0$.
3. Recover $H$ as in §2. Test the full weak identities, including
   $w_1\in V$, then both distinct actual product positions $-\beta_i$
   on this weak datum. In particular require real input pairs in $V$.
   All checks use the original coefficients through degree 44.

A passed node supplies the required seven-product program by the
[pencil criterion](PENCIL-44.md). If both residuals have degree at
most 12, equality of the twenties also forces equality of the
twenty-fours by monic division of $Y$ by $G$. For necessity, every
genuine solution gives one of these nodes by §§1–3, with the stated
generic guards. Any two genuine solutions giving the same node agree
as weak data and unordered positions by MARKED-CONORMAL-7. Thus the
number of passed nodes counts the genuine normalized solutions
modulo exchanges, without cancellation by orientation.

The implicit polynomial is target-dependent through its coefficients.
One needs its derivatives in the indicated target directions to use
(2). Drawing just the fixed-target plane curve does not supply them.

## 5. A scalar comparison at actual projected crossings

If the two local branches already come from actual single marks,
carry along their known factors instead of reconstructing them.
Assume distinct positions and nonzero row 12 of the first residual.
Then for general $Y$ the test that the two branches give one genuine
pair reduces to
$$
                             G_1(Y_4)=G_2(Y_4).                     \tag{3}
$$
Here $Y_4$ is the coefficient of $X^4$ and the argument of $G_i$
is a real scalar. The real input condition is assumed for each
actual mark.

To prove this, first note that at a general $Y$ only finitely many
pairs of distinct unordered finite marks lie over common $(d,e)$.
Indeed by birationality in §2, over a dense open subset of the
44-dimensional image there is only one unordered preimage. Other
points of the image have dimension at most 43. Their fibers in
$(d,e)$ for a general $Y$ are finite or empty. At any such labels
there are only finitely many actual finite marks by
[ONE-ORDER-7 §1](ONE-ORDER-7.md).
Adding a multiple of $X^4$ changes only the final readout. There is
a bijection of all marked data preserving $G,d,e,\beta$ and the row
12 of $w$. Thus for general values of the other rows there is a
fixed finite list of pairs independent of $Y_4$. For $G_1\ne G_2$
the polynomial $G_1-G_2$ has degree at most 16 and only finitely
many roots, since the shared leading rows are $1,0,2u+d,2v+e$. The exceptional values in (3) lie in a constructible
set of dimension at most 42 over the complexes. This establishes
the uniform general-target assertion. For actual data equality
of the polynomials $G_i$ recovers the same $F,w$ and then the same
$V,H$ as above. The two marks now lie on the same weak datum,
as required. For an individual target outside the generic guarantee
one can compare the full polynomials directly.

## 6. Rank and recovery check

Run [node_jet7.py](node_jet7.py) with Python, python-flint and
assertions enabled. The [replay](node-jet7-replay.txt) uses the
two marks of [crosscheck7](crosscheck7.py) modulo 65537. Here are
the conventions for the computation.

* With $d$ and the top three rows fixed, the first coordinate in
  the 40-input Jacobian of [onediv7](onediv7.py) is $e$.
  Each row of the Jacobian is an output velocity. The first
  column of the inverse is the normal $k$ on $D$. The determinants
  for the two marks are 63270 and 40404.
* For fixed $e$ differentiate the Jacobian paired with $k$ in
  each of the 39 remaining inputs. The six nonzero symmetric
  samples at increments $\pm1,\pm2,\pm3$ are exact through degree
  six. With fixed $e$, each output has degree at most four in
  any one input separately, so the derivative calculation applies.
  Pull the resulting symmetric form back by the inverse Jacobian
  on the tangent image. Entries off the tangent space are immaterial.
* To check (2), form the cubic from both branch forms and include
  a nonconstant unit. Choose $v_0$ with $k_i(v_0)=0,\ k_j(v_0)=1$.
  If $q,l,c$ are the coefficients at $t,t^2,t^3$ in
  $P_3(y+tv_0)$, the quotient in (2) before multiplying by $-2$
  is $q-k_j l+k_j^2 c$ on $\ker k_i$. The script checks the
  recovered form on the entire kernel.
* Both ranks are 12 and 45 at each mark. The script recovers
  $\beta=58452,25304$ respectively, and the entire $F,G,w$ coincide
  at the two marks and agree with the direct construction.

These modular ranks give nonzero minors in characteristic zero. The
cubic check uses the product of the two local branches, without
constructing the global polynomial $P$. No assertion about the
number of real nodes at an arbitrary target follows from this check.
