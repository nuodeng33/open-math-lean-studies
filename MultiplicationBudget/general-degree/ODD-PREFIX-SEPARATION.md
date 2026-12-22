# The third spaces at the odd ends stay apart after arbitrary affine changes

Use the real histories and the even and odd rescaling in [THIRD-DROP](THIRD-DROP.md).
The permissible lower and upper degrees $(r,n)$ are
$$
                       (32,44),\quad (44,56),\quad(32,56).
$$
Put $k=n-r$. Work at the corresponding budgets $6,7,8$.
The lower degree uses **all** histories. The upper program in
this result uses the selected odd-end inverses at the fifth
drop in the dominant seven-product history or in history 39.

The two directions of the orbit and fiber construction are
treated in [ORBIT-FIBERS](ORBIT-FIBERS.md). Here the conclusion concerns these
specific upper inverses. Other upper inverses may have a matching prefix. The
two targets can have an exact prescribed polynomial quotient,
can both be general and regular, and their remainder may tend
to infinity. Even allowing independent, arbitrarily large
affine changes of input, the upper inverse in this construction
cannot have the same first three spaces as **any** lower inverse.

## 1. A continuous affine invariant of the third space

A third space with pivots $0,1,2,4,8$ has a monic quartic
representative, and a monic octic unique modulo the earlier
space. Center the octic by its own seventh coefficient. For
the prefixes considered here, the monic quartic then has
zero cubic coefficient, since the octic is a product of
two such quartics modulo the old space. The centered octic
therefore has well-defined entries
$$
                U=[H]_6,\qquad V=[H]_5,\qquad W=[H]_3.
$$
Adding an arbitrary element of the old space to the octic
does not change them. The same conclusion holds for the
actual third spaces recovered by the polynomial prefix
normalization.

Away from $(U,V,W)=(0,0,0)$ define
$$
       J=\frac{|V|^{10}}{|U|^{15}+|V|^{10}+|W|^6}.                  \tag{1}
$$
The three powers have common dilation weight 30. Thus $J$ is
unchanged by every real invertible affine change of input and
by the choice of basis. It is continuous on this pivot chart
where defined. Equivalently normalize the denominator to one
by positive dilation, allowing the residual reflection of
$V,W$. Separation in $J$ is separation even on this compact
normalized set of shapes. In a fixed lower affine frame the
upper spaces cannot converge to a lower space with $J$ bounded
away from zero. One should not replace this last assertion by
ordinary Grassmann distance after **both** frames are allowed
to collapse to a point where (1) is undefined.

## 2. All general lower inverses stay away from zero

There is a nonempty Zariski open subset of lower exact-degree
targets such that in a neighborhood of each of its real points
the value of $J$ is defined and bounded below by a positive
constant for all actual lower inverses. This assertion also
holds for limits of such third spaces in that neighborhood
when the lower targets converge to its given general point.
The lower point can be required to have real regular inverses
on a nonempty Euclidean open set.

Here is the algebraic justification. Use the ordered square
charts in [POLAR-LIFT](POLAR-LIFT.md) §1 for 32 and 44 after the free target
normalizations. By the classification and the recovery in
that section, the other histories and the exclusions needed
for the ordered descriptions have images in proper algebraic
subsets. In each square chart the third coefficient $V$
in (1) is a nonzero polynomial in independent prefix
coordinates. Its zero set also has nondominant image.
After deleting a further proper target locus each generically
finite chart can be taken finite. For an elementary boundedness
proof, take polynomial equations over the target for each source
coordinate, and also for $1/V$, and invert the finitely many
leading denominators. The elementary root bound on a small
compact neighborhood gives uniform bounds on the coordinates
and on $1/V$. It also bounds the normalized third spaces
away from degeneration. Taking the finite list together
proves the claim. Uncentering and leading scaling preserve
$J$. By applying the inverse changes, the same lower bound
works throughout any affine orbit of the given lower target,
even if this orbit is unbounded. For moving lower targets one
can apply the local assertion after undoing such changes.

## 3. Uniform collapse of the odd-end invariant

In the normalized upper charts of THIRD-DROP §2 write
$$
   H=X^8+uX^6+\epsilon vX^5+\epsilon wX^3,\qquad
   L=X^4+dX^2+\epsilon eX ,
$$
where these expressions give the coefficients relevant to
(1). The reduced twelve has tenth entry $u+d$. Suppose the
normalized parameters are bounded, $\epsilon\to0$, and
$$
    |w-ue-vd+2de|\ge c_0>0,\qquad
        a u+b d\longrightarrow0,                                 \tag{2}
$$
where $(a,b)=(4,3)$ at 44 and $(5,4)$ at 56. The latter
is exactly decay of the second output drop. All selected
upper inverses below have these properties. Then
$$
                           J=O(|\epsilon|^4).                       \tag{3}
$$
Indeed if $|u|$ is bounded below the first denominator term
of (1) gives even $O(|\epsilon|^{10})$. Otherwise, uniformly
when $|u|$ is sufficiently small and the index large,
$|d|$ is small by (2). The guard forces $|w|\ge c_0/2$,
and the third denominator term gives (3). This proof
requires no extra check of the sign or magnitude of $u$
at a seed.

Equations (1)–(3) now give separation for **every** choice
of rescalings and translations, without knowing the lower
program or choosing a lower sheet. Restoring the original
upper variable has no effect on this conclusion. The same
separation applies to the seventh-drop inverses whenever
the analogous boundedness and guard conditions hold.

## 4. Fixed division with an expanding space of remainders

Let $D$ be any fixed real monic polynomial of degree $k$.
A nonmonic divisor is reduced to this case by leading scaling.
Take a general real monic $P$ of degree $r$ and set
$$
            Y_{\lambda,R}=D(X)P(X+\lambda)+R(X),\qquad
                         \deg R<k.                                 \tag{4}
$$
Then $\pi_D Y_{\lambda,R}=P(X+\lambda)$ exactly. There is
a finite $\lambda_0$ where the centered third drop $\beta$
has a simple real zero and the fifth drop $\gamma$ is nonzero.
These entries are independent of $R$.

To verify the assertion, center the two factors separately
as $D_0,P_0$. Up to an affine reparametrization of $\lambda$
with nonzero derivative the centered product is
$$
                  D_0(X-r t)P_0(X+k t).
$$
For a centered monic factor $F$ write $A_F,B_F$ for its second
and third drops. Its third log drop after replacing $X$ by
$X+c$ is $B_F-2c A_F+(\deg F)c^3/3$. Thus for the product
$$
       \beta=B_D+B_P+2(r A_D-k A_P)t
                              +kr(k^2-r^2)t^3/3 .                   \tag{5}
$$
The cubic term is nonzero. Varying $B_P$ shows that the
discriminant is generically nonzero. At the finitely many
roots the fifth drop depends on the centered fifth drop of
$P$ with coefficient one, and the latter does not affect
(5). Thus generically none of the roots is also a fifth-drop
zero. At least one root is real. The same argument works
locally on a chosen simple real root sheet.

Let $\lambda$ tend to such a $\lambda_0$ from either side,
with $\beta\ne0$. In the notation of THIRD-DROP (3) choose
the corresponding sign of $a_*$ and put
$$
                s^2=\beta/(a_*\gamma)>0,\qquad
                \epsilon=s^5\gamma .
$$
Here $s\to0$, $|\gamma|$ stays bounded away from zero, and
$s\asymp|\beta|^{1/2}$. Denote by $R'_i$ the coefficients of
$R$ in the centered input variable of the product. The
centering shift is bounded and independent of $R$.

For one sufficiently small constant $c>0$ all remainders
satisfying the following simultaneous bounds give a regular
upper inverse of the specified kind:
$$
 \begin{array}{ll}
     |R'_i|\le c\,s^{-(n-i)}&
                (i<k,\ i\ \mathrm{even}),\\
     |R'_i|\le c\,|\gamma|s^{-(n-i-5)}&
                (i<k,\ i\ \mathrm{odd}).
 \end{array}                                                       \tag{6}
$$
The four centered coordinates $0,1,2,4$ need no bound if
restored separately by the final readout. Indeed, after
normalization by $s^n Y(X/s)$ and division of the odd
entries by $\epsilon$, the target without remainder tends
to the certified profile $e_{n-5}+a_*e_{n-3}$, and (6)
contributes at most $c$ per coordinate. The exact normalized
product without the remainder has this convergence by direct
inspection of the weights. Taking $c$ smaller than half the
available target radius suffices. The second drop is
$O(s^2)$ since the remainder cannot affect it, verifying
(2). All parameter bounds in §3 are for the normalized solved
chart and do not include separately restored free readouts.

In particular (6) allows a ball in the **ordinary** remainder
coordinates of radius
$$
                c'\,s^{-(r-4)}
                    \asymp c'\,|\beta|^{-(r-4)/2}.                   \tag{7}
$$
Indeed the smallest exponent among the bounded rows is
$n-(k-1)-5=r-4$, on the leading odd remainder entry. The
bounded centering shift has uniformly bounded operator norm.
The exponents of $|\beta|^{-1}$ are 14 for lower degree 32
and 20 for lower degree 44. On these comparison fibers every
selected upper inverse has $J=O(|\beta|^{10})$ while every
lower inverse has $J$ bounded below. This remains true on
sequences of remainders tending to infinity, including a
fixed small positive fraction of the radius in (7).

The power in (7) is sharp for keeping the entire ball in a
bounded set of these normalized coefficients. In fact the
coefficient of $X^{k-1}$ in $R$ is unaffected by centering
and enters the normalized odd coordinate multiplied by
$s^{r-4}/\gamma$. Uniform boundedness of the normalized
solved chart bounds that coordinate. This is not a limit on
the existence of other regular upper programs for faster
growing remainders.

## 5. Simultaneous generality and the quantifiers

The forced relation in (4) is the only ambient constraint
needed in the following sense. Prescribe any Zariski open
dense condition in the joint quotient graph of monic polynomials
$$
                 \{(P',Y):\pi_DY=P'\}.
$$
It may in particular require each individual target to avoid
a separately prescribed proper algebraic subset. For general
$P$ as above and all sufficiently close $\lambda\ne\lambda_0$,
the condition holds on an open dense set of the remainders
in the ball (7). To see this, choose a nonzero polynomial
whose nonvanishing suffices on this graph. Pull back by (4)
with lower coordinate $P(X+\lambda)$. The resulting polynomial
in $P,\lambda,R$ is nonzero since $\lambda=0$ already
parametrizes the graph. For general $P$ some coefficient
as a polynomial in $R$ is a nonzero polynomial in $\lambda$.
It can vanish at only finitely many $\lambda$. The desired
claim follows, also in any open annulus of positive relative
width in the ball (7). We can take $P$ in a nonempty real
open set of regular lower programs by the existing lower
axis results and the density of the algebraic open conditions.
For the graph of unrestricted exact leading coefficients,
vary one additional common nonzero leading scalar for the
two monic polynomials and scale the remainder with it. The
same argument then applies to any prescribed algebraic open
condition on this larger graph, with that scalar also taken
generally.

Thus one may require both targets to be general and actually
regular, keep the exact quotient, and let the remainder grow
to infinity along either side. The selected upper programs
then fail to reproduce even the third space of any lower
program modulo affine equivalence. The assertion would be
stronger and is not proved here if one replaced these upper
programs by every possible upper inverse.
