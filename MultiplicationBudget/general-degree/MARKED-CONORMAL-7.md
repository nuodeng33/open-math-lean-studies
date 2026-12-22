# Unique marked weak factorization on the same three-gate space

Work over the complex numbers with a centered monic target of degree 44.
Use the dominant history of [SEVEN-FLAG](SEVEN-FLAG.md). Put
$$
 E=\langle 1,X,X^2,X^4\rangle,\qquad
 H=X^8+uX^6+vX^5+b_4X^4+w_3X^3+b_2X^2+b_1X,\qquad
 L=X^4+dX^2+eX,
$$
$$
 W=E+\langle H\rangle,\quad T=HL,\quad V=W+\langle T\rangle .
$$
A weak factorization is $Y=FG+w$ with $w\in V$ and monic $F,G\in V^2$
of degrees 24 and 20. The square of a space denotes the span of
products. A mark is a product modulo $V$ in the pencil $F+\ell G$,
including the position $G$ at infinity. Throughout, a two-mark
point requires **different pencil positions**.

**Theorem.** At a general target $Y$, take **any** weak factorization
with two marked positions. Every weak factorization with at
least one mark and the same three-gate space $W$ coincides with it, including
$V,F,G,w$. The only marks are the original two, up to input order.
Equivalently one can fix $(d,e)$ in place of $W$. This applies to
all actual complex competitors, including a possible mark at infinity.
It leaves open the number of completely unmarked competitors at the
same $W$. [NODE-JET-7](NODE-JET-7.md) applies the result to a plane curve.

**Stability.** As $(Y,d,e)$ tends to such a general two-mark value,
all normalized one-mark data stay bounded. Every accumulation
point is one of the original marks, allowing the two input orders.
The assertion holds equally with $(Y,u,v)$ by the top rows.

## Tangent spaces

The logarithmic drops $2,3,5$ of $Y$ are those of $H^4L^3$ by
[PENCIL-44](PENCIL-44.md). Thus at fixed $Y$, fixing $W$ fixes
$(d,e)$ and conversely. On $h=w_3-ue-vd+2de\ne0$ we have
$$
 V^2=\Pi_6+H\Pi_6+\langle H^2,HT,T^2\rangle
$$
with $\Pi_i$ the polynomials of degree at most $i$.
Use [MARKED-CURVE, §§1–3](MARKED-CURVE.md) for the dimension exclusions
and the two-mark chart. At general $Y$ every actual two-mark point
has $h\ne0$ and both marks finite. It lies in the irreducible
43-dimensional polar family of [CUBIC-LINE](CUBIC-LINE.md) with
$\kappa\ne0$. The two marks are the only ones and have unique
unordered input pairs. In the polar notation
$$
 F=P_\pm+\beta_\pm G+f_\pm,\qquad
 \beta_\pm=z_{24}\mp2\sqrt{\kappa},\qquad f_\pm\in V .
$$

Fix $d,e,u,v,w_3$ while varying the polar data. The output variations
lie in $D=\Pi_{38}+\langle X^{40}\rangle$ of dimension 40.
The restricted differential has rank 38 with image $M$ by the
certificate below. Let $k_0,k_1$ span its annihilator and let
$\mathrm{II}_k$ on $M$ be the output second derivative paired with
$k=ak_0+bk_1$ after lifting by the inverse differential on $M$.

Use the incidence of a polar point and a marked competitor over the
same $Y,d,e$. It suffices to study a general point of each component
dominant over the polar source. Indeed the remaining components
have image of dimension at most 42 in the target. At a general point of a dominant
component, generic smoothness in characteristic zero gives a local
analytic section over the polar source. Restrict this section to
the 38 variations above. The competitor's five fixed coordinates
are then constant too. Its output differential must contain $M$.
This argument also applies to a locally chosen original mark.

Write primes for the competitor. Two common test spaces are
$$
 C=W^2=\Pi_6+HE+\langle H^2\rangle,\qquad
 J=\Pi_{18}+\langle X^{20},F\rangle=\Pi_{18}+\langle X^{20},T^2\rangle .
$$
Their dimensions are 12 and 21. Indeed $F-T^2$ has degree at most 20
with zero row 19. In particular $C\subset (V'^2)_{\le16}$.
Both $G'$ and $F'$ belong to $J$ since $H'-H\in E$, and
$T'^2-T^2$ has degree at most 20 with row 19 zero.
Also $JC\subset D$. The certificate gives rank 21 for
$$
 \mathcal A:J\longrightarrow C^*\oplus C^*,\qquad
 Z\longmapsto(k_0(Z\,\cdot),k_1(Z\,\cdot)).                         \tag{1}
$$
Thus $ZC\subset M$ is impossible for nonzero $Z\in J$.

At infinity, $G'$ is a product of degrees 12 and 8 modulo $V'$.
Its two monic inputs without constants have four and three free
entries below their leading terms. The chart therefore has
$3+(4+3+6)+16+6=38$ parameters at fixed labels. The output
differential would equal $M$ and contain $G'C$ by varying $F'$,
contrary to (1).

## The second derivative test

At a finite mark use independent $G'$ and
$$
 F'=(T'+U_1)(T'+U_2)+\beta G'+f,\qquad
 U_i\in\langle H',X^4,X^2,X\rangle,\qquad f\in V'.
$$
Here $\ell=-\beta$. This chart has $3+15+8+1+6+6=39$ parameters.
Varying $G'$ by $c\in C$ gives output derivative $Zc$ where
$$
                    Z=F'+\beta G',\qquad \theta=2\beta.
$$
By (1) the rank is 39. Hence the competitor differential is
injective and has a unique projective normal $k$ in the pencil above.
In particular $k(ZC)=0$.

Write $\mathcal A Z=(-br,ar)$ with $r\in C^*$ nonzero. For
$c\in\ker r$ the vector $Zc$ lies in $M$, so its lift through the
local section must be exactly the pure $G'$ variation by $c$,
by injectivity. Differentiate the equality of outputs twice and
pair with $k$, which kills the second derivative of the section
after application of the competitor differential. This gives
$$
 B(c,c')=\mathrm{II}_k(Zc,Zc')-\theta k(cc')=0
                   \qquad(c,c'\in\ker r).                         \tag{2}
$$
Extend $\mathrm{II}_k$ to $D$ using any fixed linear projection to $M$.

## A homogeneous rank certificate

Let $[R_0\ R_1]$ be the three relations on (1), with each block
of size $3\times12$. Their vertical stack has rank six by the
certificate. Thus $-bR_0r+aR_1r=0$ is parametrized by
$$
 r=N(t_1,\ldots,t_6)^\mathsf{T}+(aD_0+bD_1)(t_7,t_8,t_9)^\mathsf{T},
$$
where $N$ spans the common kernel and
$[D_0\ D_1]$ is a right inverse of the stack. Solve
$\mathcal A Z=(-br,ar)$ with a fixed left inverse. The nine
coefficients of the variables $t_i$ in $Z$ are homogeneous in
$(a,b)$ of degrees $\nu=(1,1,1,1,1,1,2,2,2)$.
The corresponding degrees in $r$ are $\nu_i-1$.

For basis vectors $e_i$ of $C$ put $v_{ij}=r_i e_j-r_j e_i$.
Use (2) on pairs $v_{ij},v_{kl}$ with $i<j$, $k<l$, $i\le k$,
$j\le l$. Multiply each of the 1716 equations by both $a$ and $b$.
The resulting linear system has columns
$$
 t^\alpha a^{m-q}b^q\quad(|\alpha|=4),\qquad
 \theta t^\alpha a^{m-q}b^q\quad(|\alpha|=2),
 \qquad m=\nu\cdot\alpha,\quad 0\le q\le m .
$$
These are 3300 columns. The [standalone script](marked_conormal7.py)
and [replay](marked-conormal7-replay.txt) certify rank at least 3298.

Each of the original marks supplies a kernel vector. From any
lifted vector one can linearly extract
$(Z^{\otimes4},\theta Z^{\otimes2})$ by the displayed degrees.
The two $Z_\pm=F+\beta_\pm G$ are linearly independent. Hence
the original vectors span the kernel. No other monic $Z$ can
occur. Indeed contracting tensor slots with the degree-24
coefficient recovers $Z$, $Z^{\otimes2}$ and the scalar $1$
from $Z^{\otimes4}$. A mixture with weights $s,1-s$ must satisfy
$s(1-s)(Z_+-Z_-)^{\otimes2}=0$. The second tensor then gives
$\theta=2\beta_\pm$ with the same choice of sign.

Consequently
$$
          (G'-G)\big(Z-\beta(G'+G)\big)=w-w'.
$$
The second factor has degree 24 and the right side has degree at
most 12, forcing $G'=G$, then $F'=F$ and $w'=w$. At a general
polar point the $T$ readout in $w$ is nonzero. Thus
$V'=W+\langle w\rangle=V$. Even the normalized prefix is recovered.
Indeed for $H'-H=c_4X^4+c_2X^2+c_1X$ the inclusion
$(H'-H)L\in W$ imposes
$$
 \begin{pmatrix} d-u&1&0\\ e-v&0&1\\-w_3&e&d\end{pmatrix}
 (c_4,c_2,c_1)^\mathsf{T}=0 .
$$
The determinant is $-h$. This proves the asserted uniqueness.

The two original normals are distinct. Otherwise the common $k$
would kill $(Z_+-Z_-)C$, hence $GC$. The certificate gives rank
two for the two rows $k_i(GC)$, excluding this possibility.

## Excluding escape

Work on the base open $h\ne0$, which depends only on $(Y,d,e)$.
Consider the graph of the finite marked chart over this open,
closing its 44 affine parameters in $\mathbb P^{44}$.
These are the five labels $d,e,u,v,w_3$ and the 39 coordinates above.
Let $B_*$ denote the irreducible 43-dimensional closure of the
two-mark values in this base. The 44-dimensional graph closure has
boundary at infinity of dimension at most 43. If the boundary
contained a point over a general value of $B_*$, some boundary
divisor would dominate $B_*$. Take the normalization and a divisor
over it with this property. The normalization is smooth at a
general point of that divisor, and the divisor maps locally
biholomorphically to $B_*$ there by generic smoothness, equality of
dimensions and the complex analytic inverse function theorem.

Choose local coordinates $x$ on $B_*$ consisting of the five labels
and 38 independent output rows, possible by the polar differential.
The labels are polynomial functions on the base by the top rows.
The pullbacks of these 43 coordinates and a transverse
parameter $t$ give local coordinates $(x,t)$ on the normalization,
with divisor $t=0$. Near a general point, $t\ne0$ lies in the
finite chart. Fix $x$ at its central value. Using the last 38
coordinates of $x$ for differentiation at fixed $t$ gives output
tangent spaces $M_t$ and paired second derivatives tending to
those of the original polar source at $t=0$. Pairing with a normal
removes the second derivative of a change of coordinates.

The argument of (1) and (2) applies at each small $t\ne0$ with this
38-dimensional slice as the source. The spaces $C,J$ stay fixed.
Use continuously varying bases and inverses on the same pivot
opens. The homogeneous matrices and the linear maps extracting
$(Z^{\otimes4},2\beta Z^{\otimes2})$ therefore converge. Normalize
the lifted kernel vectors to unit norm and pass to a subsequence.
The limiting vector is nonzero in the original two-dimensional
kernel. On this kernel, extracting the fourth tensor and contracting
**one** slot against row 24 is injective, since it sends the original
vectors to the independent tensors $Z_\pm^{\otimes3}$.

It follows that $Z,\beta$ remain bounded. Indeed on the unit vectors
the extracted fourth and second tensors are bounded, while the
contracted fourth tensor stays away from zero. For the same
normalization the norm ratio of fourth tensor to contracted tensor
is $\|Z\|$ in Euclidean tensor norms, and the ratio of second tensor
to contracted tensor is $2|\beta|/\|Z\|$. Since $Z$ is monic,
the limiting extracted pair is a nonzero scalar multiple of the
pair for the limiting $Z,\beta$. The mixture argument above identifies
it with one of the two original choices.

In $Y=(Z-\beta G')G'+w'$ the rows 43 down to 24 determine
$G'_{19},\ldots,G'_0$ successively with coefficient one. Thus
$G',F',w'$ are bounded and have the original limits. The row
$w'_{12}$ tends to the nonzero original readout. Modulo $W$ the
vector $w'/w'_{12}$ determines $T'$, so the matrix of determinant
$-h$ above recovers bounded prefix coefficients. Monic division and
the pivot basis now bound all factor coordinates. The two inputs
are bounded as well. In the notation of MARKED-CURVE, their
difference in $(H',L,X^2,X)$ has bounded square coordinates
$q(a,b,c,d')$. Its first coordinate $a^2$ tends to a nonzero value
by the generic two-mark guard. The next two bound $c,d'$, and
$2cd'-hb^2$ bounds $b$. Their sum is recovered directly from
$F'-\beta G'$ modulo $V'$, so $f$ is bounded too. This contradicts
a point at infinity in the parameter compactification.

The actual infinite-mark chart has dimension 43. Its image closure
cannot contain $B_*$, since otherwise its constructible image would
contain a general point of $B_*$, already excluded. This proves
stability, including sequences of arbitrary nearby labels.
The exceptional loci on $B_*$ have dimension at most 42 and thus
can still be discarded in the target $Y$ alone.

## Reproduction

Run **python -B marked_conormal7.py** with NumPy and python-flint.
Use the first 43 values obtained by multiplying a seed of 3
successively by 48271 modulo 2147483647 and reducing each result
modulo 1009. The script computes the polar differential and
second derivatives by interpolation on $0,\ldots,9$ and polarization.
The total output degree in the parameters is at most nine.
For the homogeneous matrix the coefficients before multiplying by
$a,b$ have degree at most seven. Interpolation at $(1,s)$ for
$s=0,\ldots,7$ gives all homogeneous coefficients, including
those for $a=0$. The basis choices use pivot opens. All ranks
are witnessed by nonzero minors modulo 1009, so they hold as
lower bounds at a general polar point in characteristic zero.
The argument uses the entire homogeneous coefficient matrix and
requires no root search in a finite field. A [second check](marked_conormal7_check.py)
compares direct evaluations on pairs of test vectors with the assembled
quartics for two examples. At seed 2 it constructs both independent
kernel vectors explicitly and checks the rank again.
