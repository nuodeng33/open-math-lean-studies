# Whole low planes from a common limiting third space at degree 56

Let $h=(N_5,\ldots,N_{54})$, $A=N_4$, $B=N_3$ for a centered
monic target of degree 56. The first three rows are free.
[QUARTIC-COMPETITION](QUARTIC-COMPETITION.md) asks whether any
projected gap of the eleven tilted histories overlaps a gap
of the other 21.

**Theorem.** There is an irreducible hypersurface in the 50 high
coordinates parametrized by the 49 entries in (1). At every general
real parameter with positive spacing the corresponding high block
has an open neighborhood in $\mathbb R^{50}$ on which

* **48, 54 and 56 together** cover every $(A,B)$ in same-degree
  real closure. Thus no projected tilted gap occurs, irrespective
  of what the horizontal histories do.
* On any prescribed compact set of $(A,B)$, **48 and 54 alone**
  give coverage after shrinking the neighborhood. The programs
  off the local hypersurface are exact and regular.
* On a nonempty open part of the parameter family, 48 and 54
  by themselves give **the entire plane** on one common high
  neighborhood, again exactly off the local hypersurface. The
  two families of nearby programs have a strict joint advantage.
  Neither local family suffices on its own. We make no such
  negative assertion about either complete history.

Here a general parameter avoids a specified proper algebraic
subset. No assertion that every real point of the complex
hypersurface has a real parametrization is required. The proof
uses different paths to a limiting third space $\Pi_4$.
It does not require this space together with the limiting
fourth space to be realizable by four products.

## 1. The common map

Write $[i]_V$ for the linear combination on the ordered list $V$
starting with coefficient $z_i$ (indexing from zero), flattening
nested lists. Put $t=z_0$ and take $L\in X^3+\langle X^5,X^6,X^7,X^8\rangle$.
Use
$$
\begin{aligned}
 Q&=X^4+tX^3,\qquad H=X^{10}-tX^9+[1]_{(X^8,X^7,X^6,X^5)},\\
 U&=(L,Q,X^2,X), \qquad V=(H,U),\\
 T&=(H+[5]_U)(Q+[9]_{(X^2,X)}),\\
 M&=T+[11]_V,\quad R=H+[16]_U,\quad
 D=[20]_V,\quad K=[25]_V,\\
 P&=M^2-D^2+z_{30}(R^2-K^2),\qquad J=MR-DK,\quad z_{30}>0,\\
 W&=(J,T,V,1),\qquad W'=(J,T,V),\\
 F&=P+[31]_W,\quad G=P+[39]_{W'},\\
 Z(z,L)&=FG+[46]_{(J,T,H)},\qquad
                 N=Z(z,L)+rL+aQ+\Pi_2 .
\end{aligned}                                                       \tag{1}
$$
Thus $z$ has 49 entries, $0$ through 48. Write $g(z,L)$ for the
high block of $Z$, and put
$$
            f(z)=g(z,X^3),\qquad
            l(z,L)=Z_3-t Z_4,\qquad l_*(z)=l(z,X^3).
$$
At $L=X^3$ the last five low readouts give **every** low vector
with the high block fixed. For all $L$ the required coefficients
are
$$
              a=A-Z_4,\qquad r=B-tA-l(z,L).                        \tag{2}
$$
The degree-14 register $T$ has zero next coefficient. The monic
$P,J$ have degrees 28 and 24 and $P$ is centered. Use the two
actual products
$$
             (M\pm sR)^2-(D\pm sK)^2=P\pm2sJ,\qquad s=\sqrt{z_{30}},
$$
each by multiplying a sum and a difference. Thus once $X^2,Q,L,H$
are available after four products the other four suffice for
exact output degree 56.

## 2. Two transverse real approaches and a third one-sided approach

Take $t\ne0$ and write $e_j=X^j$. We use $L_i=X^3+q U_i(z,q)$
analytic at $q=0$ with $u_i=U_i(z,0)$ given by
$$
 u_{54}=e_6-2t e_5,\qquad u_{48}=e_6+5t e_5,\qquad u_{56}=e_5 .   \tag{3}
$$
Use both signs of small nonzero $q$ in 54 and 48, and $q>0$ in 56.
The size bounds are locally uniform in $z$.

**54.** Start with $X^2,Q$. Take $b=1/q$ and
$C=X^6-2tX^5+bX^3$. The product
$(Q+(b-3t^3)X)(X^2-3tX)$ supplies $C$ modulo $Q,\Pi_2$.
Use $L_{54}=qC$. For the fourth product take
$$
           (C+\alpha Q+jX^2+kX)(Q+dX^2+eX)
$$
with arbitrary $\alpha$, $d=H_8+2t^2-\alpha$,
$e=H_7-b+2t(d-\alpha)$. Strip row six by $C$, row four by $Q$
and rows zero through two freely. The desired remaining rows
five and three of $H$ are $H_5+2tH_6$ and $-bH_6$. Their
matrix in $j,k$ is
$$
  \begin{pmatrix}3t&1\\ e-b-td&d-t^2\end{pmatrix},
  \qquad \det=2b+2tH_8+t^3-H_7 .
$$
It is invertible on both tails. Undo the stripping for $H$.
The two products are $4+2,6+4$.

**48.** Put $\lambda=-1/(7tq)$ and
$$
 \begin{aligned}
   c&=H_8+6t^2-\lambda,\quad d=H_7+3tc-2t\lambda,\\
   m&=H_6+3td-c\lambda,\qquad e=H_5+2tm-d\lambda,\\
   C&=X^8+2tX^7+cX^6+dX^5+eX^3 .
 \end{aligned}
$$
In $(Q+\alpha X^2+\beta X)(Q+\alpha'X^2+\beta'X)$
prescribe $\alpha+\alpha'=c-t^2$, $\alpha-\alpha'=1$,
then $\beta+\beta'=d-t(\alpha+\alpha')$. After reducing by $Q$
solve $\alpha\beta'+\alpha'\beta-t(\alpha\alpha'+t(\beta+\beta'))=e$
to get $C$ modulo $Q,\Pi_2$. Now
$$
        (C+mQ+vX)(X^2-3tX)+\lambda C
$$
gives $H$ modulo $Q,\Pi_2$ with
$v=t(-3te-3t^2m)-\lambda e$. This is $4+4,8+2$.
Take $L_{48}=C/e$. Since $e=7t\lambda^2+O(\lambda)$ this is
analytic across $q=0$ after cancellation. In particular
$c/e=q+O(q^2),\ d/e=5tq+O(q^2)$.

**56.** Take $L_{56}=X^3+qX^5$. The third space with
$X^5+q^{-1}X^3$ and the fourth product in
[LOW-PLANE-56 §1](LOW-PLANE-56.md) give $H$ when
$H_8\le 2/q-3t^2/4$. Indeed row eight there is
$2/q-t^2-\alpha(\alpha+t)$ and the reduced rows at $7,6,3$
are arbitrary. Reduce $H$ by $H_5(X^5+q^{-1}X^3)$ first.
The inequality holds strictly for small positive $q$.

## 3. Bounded low data near a general center

Use row vectors in the 50 high coordinates. Let $J_f$ be the
matrix of the 49 derivatives of $f$ in order, and let
$w_i=\partial_q g(z,L_i)|_{q=0}$. Use vertical concatenation
inside determinants and put
$$
          b_i=\det(J_f,u_i),\qquad a_i=\det(J_f,w_i).
$$
For general real parameters with $t\ne0$ and $z_{30}>0$,
$$
        b_{56} b_{54} b_{48}\ne0,\qquad
                   a_{54} b_{48}-a_{48}b_{54}\ne0 .                 \tag{4}
$$
See §6 for exact witnesses. In particular $J_f$ has rank 49.
The complex Zariski closure of the polynomial image of $f$ is
therefore an irreducible hypersurface. Locally around $z_*$ in
the indicated open set we have coordinates
$$
                      h=f(\zeta)+\delta e_5 .                      \tag{5}
$$
Here $\zeta$ is a 49-vector. The local hypersurface is
$\delta=0$ in this chart.

Fix $A,B$. After substitution of (2) the high map in each of
54 and 48 has rows of derivatives $J_f,w_i+r u_i$ at $q=0$.
Variations of $r$ in (2) give no high term at zero. The two
determinants are affine in the **same** $r$ and have no common
root by (4). Hence at least one substituted map is invertible.
The real inverse theorem works with $A,B$ as additional
variables. If the nearby high point is off the local
hypersurface, then $q\ne0$ and the reconstruction in §2 is
genuine. All changes are analytic in a neighborhood of that
nonzero parameter. This gives a smooth local right inverse and
therefore full rank. On the hypersurface take limits, always
with monic degree 56.

For any compact rectangle of low data, a finite subcover now
gives one high neighborhood for the two histories. On a
preassigned compact high neighborhood the exterior of a
single such rectangle is covered regularly by 56 according to
[LOW-PLANE-56](LOW-PLANE-56.md). This proves the first two
assertions even where the stronger argument below fails.

## 4. The entire plane from 48 and 54

Write $J_f'$ for $J_f$ with its first row (the $t$ derivative)
deleted. Define
$$
 \begin{aligned}
   b_0&=\det(J_f,e_5)=b_{56},&
   c_i&=\det(J_f',w_i,u_i),&
   s_i&=\det(J_f',e_5,u_i),\\
   k_i&=b_0 c_i/b_i^2,& r_i&=s_i/b_i,& p_i&=a_i/b_i .
 \end{aligned}                                                     \tag{6}
$$
The new subscript $0$ denotes the normal scale. The $r_i$
are slopes in the calculation below, different from the
free readout $r$ in (1).

**Two-family criterion.** In addition to (4) suppose
$k_{54} k_{48}<0$. For all high blocks sufficiently close
to $f(z_*)$, 54 and 48 by themselves cover every low pair
in closure, with regular actual programs when $\delta\ne0$.

To prove this, extend the high equations by a variable $v$ by writing
$$
                   h=g(z,L_i)+v U_i(z,q).                         \tag{7}
$$
For nonzero $q$ this means $v=qr$. By $b_i\ne0$ solve
analytically for $z,v$ near $z=\zeta,v=0$ with $q,\delta$
small. Write $t_i$ for the $t$ component of the solution
and $v_i$ for $v$. For each fixed $A$ the cubic values attained
by that solution at small nonzero $q$ are exactly
$$
             \mathcal B_i(q)=A t_i+l(z,L_i)+v_i/q .                \tag{8}
$$
At $q=\delta=0$, Cramer's rule gives
$$
 \partial_\delta v_i=b_0/b_i,\quad \partial_q v_i=-p_i,\quad
 \partial_\delta t_i=r_i,\quad \partial_q t_i=-c_i/b_i.              \tag{9}
$$
The determinants in (9) are evaluated at $\zeta$. In particular
$v_i(0,\delta)$ has the sign of $\delta b_0/b_i$ when $\delta\ne0$.

If $|A|$ is large, choose $i$ with $A\delta k_i>0$. On both
sides of $q=0$, the derivative of (8) is
$$
   A\,\partial_q t_i-v_i(0,\delta)/q^2+O(1).
$$
The first two terms have the same sign by (9), uniformly
on a small fixed interval, and the first dominates the bounded
error. At $q=\eta$ and $-\eta$ for fixed small $\eta>0$,
the difference $\mathcal B_i(\eta)-\mathcal B_i(-\eta)$
has sign $-A c_i/b_i$, by the dominant term in $A$.
At $0^+$ the sign of the pole is opposite that difference.
Thus the two monotone pieces overlap in value and cover the
whole real $B$ axis. The solutions are regular by (7) and
the nonzero derivative in (8).

For bounded $A$ the values at $\pm\eta$ are uniformly bounded,
so all sufficiently large $|B|$ are attained using the poles.
These solutions too can be chosen regular. Indeed away from
the pole term $v_i(0,\delta)/q$ the function and its derivative
are bounded for bounded $A$. A sufficiently large value forces
$|v_i(0,\delta)/q^2|$ to dominate this derivative. The remaining
compact set is covered by §3. This proves the criterion.

## 5. What each local family misses

Here and below a local family means the programs of (1)–(3)
with $z$ close to $z_*$ and $|q|$ small, with **no** restriction
on $r,a$ or the free lowest entries. At a fixed nearby high
block all such programs are described by (7)–(8). Indeed $U_i$
is bounded away from zero and $g(z,L_i)$ is close to $f(z_*)$,
so (7) forces $v$ small, even when $r$ is unbounded. The statement
also holds for closure tests by first taking a slightly larger
implicit-function neighborhood and allowing movement of $h$.

Suppose $k_i\ne0$. For fixed small $\delta\ne0$ choose $A$ of
large magnitude with $A\delta k_i<0$. Write
$$
        B_i^*=A t_i(0,\delta)+l(z(0,\delta),X^3)
                               +\partial_q v_i(0,\delta).
$$
Then
$$
 \mathcal B_i(q)-B_i^*=
   \frac{v_i(0,\delta)}{q}
      +q\left(A\int_0^1\partial_q t_i(\tau q,\delta)\,d\tau+O(1)\right).
$$
The two terms on the right have the **same** sign. Their absolute
sum is at least $c(|\delta|/|q|+|Aq|)$, hence at least
$c'\sqrt{|A\delta|}$. This is a true open miss of the local
family. The bound persists in a neighborhood of the chosen data,
even with a slightly smaller constant. This proves the strict
advantage in the theorem, since for each of 48 and 54 the other
one attains this whole region when the two $k_i$ have opposite
signs. It also gives the radius scale for the possible overlap
of local misses at high data approaching the hypersurface.

## 6. Two independent exact computations

Run [joint_plane_56.py](joint_plane_56.py) with python-flint.
Use the `--compare` flag on the second script to check equality.
The identities for both two-sided approaches in §2 are checked
symbolically. Three 49-vectors in the script have $t=z_{30}=1$.
For each variable add $X^{64}$ and extract the coefficient block
with offset 64 to compute the derivative. The degree in $X$
of each coefficient before packing is at most 56 even after
introducing the two independent perturbations of $L$ at degrees
five and six. Thus higher perturbation orders cannot enter the
extracted block. For $w_{48}$ one needs only the first-order
direction (3).

The [independent computation](joint_plane_56_audit.py) instead
uses both genuine products at gates six and seven, dual numbers,
and integer elimination. It removes the factor two in the
spacing derivative at $s=1$. The two resulting lists of
36 integers agree entry by entry. In the order $56,54,48$
the first two sign lists of $k_i$ are $(+,-,+)$ and $(+,+,+)$.
All inputs satisfy (4). The first proves the nonempty open
condition in §4. The [second example](PLANE-SWITCH-56.md)
shows that even the three approaches at a single center can
miss the same targets outside compact sets. The third verifies
the second success case of the same criterion.
See [the replay](joint-plane-56-replay.txt). All calculations
use exact arithmetic with assertions enabled.

Nothing requires a generic high block to be close to the
indicated real hypersurface. The remaining issue is to control
the other high blocks or to find an actual common open miss
by all 32 histories.
