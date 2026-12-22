# Fixed factors with an open obstruction to two real product positions

Use the prefix and reciprocal coordinates of
[TWO-MARK-PROJECTION](TWO-MARK-PROJECTION.md). Thus $h\ne0$.
Fix the **entire** monic $F\in V^2$ at degree 24, independent of
the choice of the monic degree-20 high part. Modulo $V$ put
$$
   F=T^2+TP_0+[m]_{\mathcal B},\qquad
   C_F=P_0^2-4[m]_{\mathcal B}\bmod V=(p_0,2b^0,z^0).
$$
For a given admissible high part of $G\in V^2$ through degree 7
we allow changes of its coefficients in $\Pi_6$. Equivalently,
after the four free readouts, only degrees 6, 5 and 3 may change.
A completion requires two distinct finite real positions for
the pencil $F+\ell G$ modulo $V$ at which monic products of
two actual twelves are available. With such positions both $F$
and the completed $G$ are obtained in the same six-product space.

**Theorem.** Suppose $D=(u-2d,v-2e)\ne0$. There is a nonempty
relatively open set of high parts with **no** completion if
and only if
$$
       \boxed{\quad C_F=p_0 H^2-aL^2\bmod V,\qquad p_0>0,\ a>0.\quad} \tag{1}
$$
In coordinates this is $p_0>0$, $b^0=0$, $z^0=a(D,h)$.
For every other fixed $F$ all high parts outside a proper real
algebraic subset admit completions. In particular this includes
$p_0=0$. If $F$ itself represents a true mark, **every** high part
is completable. In case (1) there are also open sets of success.

On smaller open subsets of the failures of (1), allowing $F$ to
move by at most $\delta$ restores solutions at a sharp cost. The
least required norm of the three low entries of $G$ is of order
$\delta^{-1}$ as $\delta\downarrow0$, with the prefix and the high
part of $G$ held fixed. Both marks on the constructed branch can
be taken to converge to distinct genuine C products modulo $V$.
See [the quantitative argument](FIXED-FACTOR-ESCAPE.md).

This is a relative obstruction in a projection. In particular it
does not give an open degree-44 gap. The theorem concerns every
fixed prefix in the stated range. For $D=0$ an open failure even
in the joint $(F,G_{\ge7})$ data is possible by
[TWO-MARK-PROJECTION §4](TWO-MARK-PROJECTION.md).

## 1. Ordinary data with the factor fixed

Write $e_*=b^0$, $\beta=(\beta_1,\beta_2)$, $b=b'$ in the
reciprocal chart. At fixed $F$, the high parameters
$p_1,\beta,b,r$ are free, as seen by varying $R$ and the first
three coordinates of $n$ in that note. We use $x=1/\ell$ and
$$
     P(x)=1+p_1 x+p_0x^2,\qquad
     B(x)=\beta+bx+e_*x^2 .
$$
Use $\Pi(x,t),W(x,t),L_*(x),R_*(x),D_*,K,c$ and $J(x,y)$ as
in (2)–(4) of that note. In particular $D_*=D/h$. A double
value with nonzero distinct $x,y$ and $P(x),P(y)>0$ suffices.
If $F$ itself is a mark, retain $\ell=0$ and take any sufficiently
large finite second position. Its first square coordinate is
positive. Formula (1) of TWO-MARK-PROJECTION then determines all
three adjustable coefficients for any choice of $\rho$.

Unless specified otherwise, we remove finitely many proper
algebraic conditions in the high part. First let $P$ have a simple
real root. By TWO-MARK-PROJECTION §§3,5 it suffices that the three
nonzero tests (6) there hold at the root and that (8) there be
nonzero. At **any** simple root $a'$ of $P$, $a'\ne0$, and the
variables $\beta,b$ can make $\beta,B(a')$ arbitrary over the
complex numbers. Thus failure of any of the three tests at any
root lies on a proper algebraic set, by taking resultants. The
slope of (8) in $r$ is nonzero at every such root under those
tests. This uses $D\ne0$. The construction applies from either
available side with $P>0$. This settles $p_0<0$, and also
$p_0=0$ with the single guard $p_1\ne0$ on the degree of $P$.
In what follows take $p_0>0$ and $P$ without real roots. Repeated
roots can be discarded in the theorem.

## 2. A nonzero vector in the first two cross entries

Let $e_*\ne0$. Write
$$
    d_*=\frac{e_{*,1}e_{*,2}}{p_0},\qquad
    C=\tfrac12(z^0_{\rm pl}-D_* z^0_3)+D_* d_* .
$$
These entries are fixed. Require $[e_*,\beta]\ne0$ where $[v,w]$
denotes a determinant of columns. Write $C=\nu e_*+\mu\beta$.
Then
$$
     L_*(x)=x\big((r-\nu)e_*-\mu\beta\big)
                   +D_*\big(d_*x-R_*(x)\big)
$$
with the last term bounded at both ends. If $\mu\ne0$, the
infinite-end hypotheses (7) of TWO-MARK-PROJECTION hold.
In (9) there the parameters are $\alpha=-\mu$ and
$\nu_{\rm there}=\nu-r$. The limit of $J(x,0)/x$ is
$$
             d_*-z_3^0/2-h p_0\nu^2/2-h r\mu .
$$
It is nonzero generally by varying $r$. This verifies the
nonidentity condition without varying any entry of $F$.

Now let $\mu=0$, so $C=\nu e_*$. The constant
$$
                    A_*=d_*-z^0_3/2-hp_0\nu^2/2
$$
cannot be zero unless $F$ is a mark. Indeed a zero would give
(1) of TWO-MARK-PROJECTION at $\ell=0$ with $\rho=\nu$ in
all three entries. Suppose $A_*\ne0$. We impose
$[e_*,b]\ne0$ and put
$$
                    y_*=-[e_*,\beta]/[e_*,b]\ne0 .
$$
Require $B(y_*)\ne0$, again a proper exclusion. For every
sufficiently large $|x|$, the two projected lines are parallel
at a simple determinant root $y_x$ near $y_*$. This follows
by dividing $[B(x),B(y)]$ by $x^2$ and using the simple zero
of $[e_*,B(y)]$ there. The intersection parameters have a true
pole at $y_x$ in general. In fact the numerator of $t_y$,
divided by $x^2$ and evaluated there, tends to
$$
 (r-\nu)[b,e_*]+[e_*,D_*]
      \left(\lim_{s\to\infty}(d_*s-R_*(s))
                     -(d_*y_*-R_*(y_*))\right).
$$
This is nonzero off one value of $r$ since $[b,e_*]\ne0$.

As $y\to y_x$ with this $x$ fixed, the limiting ratio
$t_x/t_y=O(x^{-2})$ by the parallel directions in (3) of
TWO-MARK-PROJECTION. In the sign of $J/t_y^2$ the term
$hP(y_x)y_x/2$ dominates the term of size $O(|x|^{-1})$ from
the first position. Thus $J$ near this pole has sign $h y_*$.
At a fixed $y$ close to, but different from, $y_*$ the formulas
instead give
$$
     t_y=O(1),\qquad x t_x\longrightarrow \nu-r,\qquad
                         J(x,y)/x\longrightarrow A_* .
$$
Take the sign of $x$ to make $xA_*$ opposite to $hy_*$.
On a fixed small neighborhood of $y_*$ the only determinant
zero is $y_x$. The intermediate value theorem gives the desired
intersection before reaching it. The neighborhood avoids zero
and $x$, and $P$ is everywhere positive.

## 3. Zero first cross vector

Let $e_*=0$. Then $B(x)=\beta+bx$. Suppose first that
$c=-\tfrac12(z^0_{\rm pl}-D_*z^0_3)\ne0$. Require
$[\beta,b][\beta,c][b,c]\ne0$. The directions are independent
at every two distinct finite arguments. There is a unique
nonzero $y_*$ with $B(y_*)$ parallel to $c$.
We have $R_*(x)=O(1/|x|)$ and $L_*(x)=xc+O(1/|x|)$ as
$|x|\to\infty$. At each fixed nearby $y$, $t_y/x$ tends to a
nonzero constant by (3) of TWO-MARK-PROJECTION. At $y=y_*$
the same equations give $t_x=O(1/|x|)$, hence
$W(x,t_x)=O(|x|)$. Thus $J(x,y_*)$ has sign $h y_*$.
At a fixed neighbor distinct from $y_*$ the limit of $t_x$
is nonzero, so the term $-hp_0 x^3 t_x^2/2$ dominates in $J$.
Choosing $x$ of the same sign as $y_*$ supplies a zero between
these two nonzero test positions.

Finally $e_*=c=0$ gives $z^0=a(D,h)$ for $a=z_3^0/h$.
The test at $\ell=0$ is $-p_0\rho^2=a$. If $a\le0$ we
are done. When $a>0$ this is precisely (1), since
$L^2\equiv-D_1 LX^2-D_2 LX-hX^3\bmod V$.
This proves the generic assertion in all cases off (1). The
algebraic exclusions used in each relevant sign region are proper
for the fixed $F$, so their finite union is still proper. Nonempty
open successes for (1) follow from §1 by choosing $|p_1|$ large.

## 4. An open obstruction on the exceptional fiber

Let (1) hold. Then $e_*=c=0$, $K=h(a+p_0 r^2)/2$.
Take $p_1,r$ in a small fixed interval about zero and set
$$
      \beta=\varepsilon \beta',\qquad b=\varepsilon b'',
$$
where $\beta',b''$ are in small fixed neighborhoods of $(1,0)$
and $(0,1)$ respectively. Take $\varepsilon>0$ sufficiently small
and then fixed. All implied constants below are uniform in these
choices. The quadratic $P(x)$ is bounded below by $c_1(1+x^2)$
for $c_1>0$, so the first coordinate $p$ is positive at every
finite position. Position zero is already excluded. The determinant
of the projected directions is nonzero whenever $x\ne y$.

Here $R_*(x)=\varepsilon^2(u_0+v_0 x)/P(x)$ with bounded
coefficients. Cramer's rule, cancelling $x-y$, gives
$$
      t_x=\frac{\varepsilon A(x,y)}{P(x)P(y)},\qquad
       t_y=\frac{\varepsilon A(y,x)}{P(x)P(y)}
$$
for a polynomial of bidegree at most $(1,2)$ and bounded
coefficients. Indeed the numerator in the divided difference
of $R_*$ has bidegree at most $(1,1)$ and is then multiplied
by $[B(y)/\varepsilon,D_*]$ in the first expression.
Consequently
$$
           \big(J(x,y)+K(x-y)\big)P(x)^2P(y)^2
$$
is an antisymmetric polynomial of degree at most five separately
in each variable with coefficients $O(\varepsilon^2+|r|\varepsilon)$.
Dividing by $x-y$ gives degree at most four in each, as one
can also see by pairing exchanged monomials. The lower bound on
$P$ therefore gives the **uniform** estimate
$$
        J(x,y)/(x-y)=-K+O(\varepsilon^2+|r|\varepsilon).
$$
Since $|K|\ge |h|a/2$, this never vanishes. This excludes all
real intersections, including ones arbitrarily near the diagonal
or at arbitrarily large reciprocal coordinates. The independent
parameters varied here describe an open set of the whole admissible
high space at this $F$.

The [exact checks](fixed_factor.py) verify the reciprocal identities
and degree bounds used in this argument. See the [replay](fixed-factor-replay.txt).
