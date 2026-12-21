# Joint independence for translated and lower-dimensional queries

For both levels of quotients of one target, see [QUOTIENT-TOWER](QUOTIENT-TOWER.md).
Use [TERMINAL-MONODROMY-44](TERMINAL-MONODROMY-44.md). Let $E=\langle1,X,X^2,X^4\rangle$ and
write $W=\mathbb A^{39}$ for the essential centered monic degree-44
coefficients, indexed by $I=(3,5,\ldots,42)$. Denote the common
splitting field of all fully ordered and all polar seven-gate
inverses by $\mathcal L/\mathbb C(W)$. Its group is
$G=D_8\wr S_m$, where $m$ is the number of unlabelled inverses
and $D_8$ has order eight. The proof uses only the following
properties of the full-cover theorem.

* Three irreducible divisors of $W$ have inertia classes normally
  generating $G$. They are the ordinary fold, the position collision
  and the single-input escape.
* The defining polynomial of each of the three has nonzero
  derivative along every nonzero constant vector in $W$.
  In particular no such divisor has a nontrivial translational
  symmetry.
* Every divisorial branch component of $\mathcal L$ is weighted
  homogeneous, including any not listed above. Indeed the dilation
  $Y_j\mapsto r^{44-j}Y_j$ acts by simultaneous changes in the
  inverse data and preserves the full splitting cover up to
  isomorphism. The finite normalization and its divisorial branch
  set are preserved. The connected torus cannot permute finitely
  many components nontrivially.

The derivative property follows from the nonzero 39 normal entries
on each generic wall and distinct output weights. To see the
translation assertion directly, if an algebraic subset is invariant
by one vector it is invariant along that entire line. Every polynomial
vanishing on the subset vanishes at all integral translates and
therefore at all scalar translates.

## 1. Fixed translations and arbitrary lower-dimensional algebraic data

Let $Y$ be generic in $W$, $K=\mathbb C(Y)$, and fix any pairwise
distinct $\delta_1,\ldots,\delta_r$ in $W$. Let $L_i$ be the splitting
field for $Y+\delta_i$, over $K$. For each of any finite number of
queries take an affine-linear map $B_j:W\longrightarrow U_j$ whose
image has dimension at most 38. Replace $U_j$ by the image. Allow
**any** finite algebraic data over $\mathbb C(U_j)$ evaluated at
$B_j(Y)$, and take its full normal closure $C_j$ over $K$. Write
$C=C_1\cdots C_s$. Then
$$
 \boxed{\displaystyle
    \operatorname{Gal}(L_1\cdots L_r\, C/K)
      = G^r\times\operatorname{Gal}(C/K).}                     \tag{1}
$$
Thus every upper group remains unchanged even given all the other
upper inverses and all the lower-dimensional data simultaneously.
There is no assumption of independence among the $C_j$. In
particular their affine maps can together have full rank.

**Proof.** Fix $i$ and any one of the three generating divisors $D$
of the standard upper problem. In the common input coordinates its
translate is $D-\delta_i$. For $i'\ne i$ this cannot be a divisorial
branch component for $Y+\delta_{i'}$. Otherwise
$D+(\delta_{i'}-\delta_i)$ would be weighted homogeneous. Applying
the dilation with $r=2$ gives a translational symmetry of $D$ by
the nonzero vector
$$
     (\operatorname{diag}(2^{44-j})-I)(\delta_{i'}-\delta_i),
$$
which is impossible. This excludes the entire branch set of the
other cover as a source of ramification at the generic point,
without assuming a classification of its other divisors.

Likewise each divisorial branch component from $C_j$ is invariant
under translations by $\ker B_j$. Indeed after a linear coordinate
change it is obtained from the finite normal extension of the
image field by adjoining independent variables. Equivalently the
finite étale open set on the image pulls back to one on the full
space and any excluded hypersurface is a cylinder. The kernel
contains a nonzero direction, whereas $D-\delta_i$ is not invariant
under any such direction. Thus all $C_j$ and their compositum
are unramified at its general point.

Take a meridian at a general point of $D-\delta_i$, or use inertia
in the finite normalization of the compositum. Its action is trivial
on all fields other than $L_i$, and in $L_i$ is the given inertia
generator up to conjugacy. One can take a single such element in
the compositum because the local loop is common to the finite
family. The group of the compositum projects onto the whole group
of $L_i$. Conjugating the three supported elements therefore
produces the full $i$-th direct factor, acting trivially elsewhere.
Repeat for each $i$. Restriction onto $\operatorname{Gal}(C/K)$
is surjective as well. This proves (1).

## 2. A version with a common higher-dimensional source

Let $Z$ be generic in a finite-dimensional affine space $S$, and
use surjective linear maps $A_i:S\to W$. For each distinct kernel
choose **one** such map, and take any finite family of distinct
translations of its output. Allow any finite family of lower-rank
affine queries of $Z$, each of rank at most 38, with arbitrary
finite normal fields as above. The same product conclusion holds
for all these upper queries, one copy of $G$ per translated output.

In fact the pullback of a generating divisor by
$A_i Z+\delta$ is irreducible and has precisely $\ker A_i$ as its
translation directions. A different upper kernel has the same
dimension and is not contained in this kernel. A lower-query
kernel has larger dimension. Each of their branch components is
invariant along its entire kernel, so it cannot coincide with the
chosen generating divisor. Translations attached to the same
linear map are handled by §1. Nothing is claimed about two
arbitrary linear isomorphisms of the same quotient with identical
kernel. Independent extra free variables or changing the translations
by elements of the four free readout rows do not add new upper
blocks. Distinctness of translations is always tested in $W$.

## 3. Geometric independence and specialization

For the fixed translations in §1 the compositum $L_1\cdots L_r$
is regular over the field of every proper affine-linear projection
of $Y$. More precisely the geometric group on a general parallel
line of **any** fixed nonzero direction is $G^r$. Each of the
translated generating divisors is transverse to that direction
at a general point and hence dominates the line-parameter space.
The supported inertia above fixes the algebraic closure of the
line-parameter field, since the corresponding valuation restricts
trivially to it. The geometric group is normal, so again contains
each full direct factor. As usual one may spread out over a
nonempty open subset of the parameters to obtain the assertion
for numerical complex general translates. For a smaller projection
choose any one nonzero direction in the kernel. The argument also
works on a general translate of a fixed nonconstant polynomial path. After adjoining its parameter the substitution $Y=y+\gamma(T)$ is
a polynomial automorphism, and differentiation along the path is
a nonzero linear combination of partial derivatives of distinct
weights, written in the original shifted target coordinates over
$\mathbb C(T)$.

Here is one useful fixed-divisor specialization. Let $D$ be an
arbitrary fixed monic degree-12 polynomial. Choose a monic $P$
with next coefficient $-D_{11}$ so that $DP$ is centered. The
remaining 31 coefficients of $P$ are free. Let $R$ have the eight
coordinates of a remainder in $\Pi_{11}$ modulo $E$. The map
$$
                      (P,R)\longmapsto Y=DP+R\bmod E
$$
is an affine isomorphism onto $W$, since division recovers $P$.
Centering $P$ itself is a fixed translation. Let $M$ be the joint
splitting field of the three six-gate inverse charts of $P$, with
group $G_6=W_a\times S_b\times W_c$ as in [JOINT-MONODROMY-15](../degree32/function-field-abc/JOINT-MONODROMY-15/README.md).

Take any fixed $\delta_1,\ldots,\delta_r\in\Pi_{11}$ distinct
modulo $E$. For a **general constant** $R$, the joint group over
$\mathbb C(P)$ of $M$ and the complete upper inverses at
$DP+R+\delta_i$ is
$$
                         G_6\times G^r .                          \tag{2}
$$
First treat $R$ as independent variables and use (1). After extending
the constants to $\overline{\mathbb C(R)}$, all upper supported
inertias persist because their generating divisors dominate the
$R$-space: a nonzero $P$-direction suffices. The lower group is
unchanged under this extension since it is defined over the
independent $P$-space with algebraically closed original constants.
The resulting subgroup therefore contains the whole upper product
and projects onto $G_6$, giving (2) geometrically. Specialize by
spreading out the geometrically integral joint splitting cover
on a finite étale open set. This gives a nonempty Zariski open set
of common remainders, allowed to depend on $D$ and on the prescribed
translations. Free remainder entries in $E$ may be arbitrary. This
does not assert (2) on every exceptional constant remainder slice.

## 4. Implication for selection rules

By (1) and (2), even knowing all seven-gate sheets at any finite
number of translated upper queries leaves all three orders and
their joint monodromy unchanged for the indicated lower problem.
The same holds if the translated queries are supplied for every
constant translation at once. Every algebraic expression involving
them uses a finite subfamily. The restriction on towers of radicals
and steps of degree at most five in [ALGEBRAIC-DESCENT §5](ALGEBRAIC-DESCENT.md) still applies
after adjoining all those upper fields.

The independent-query statement requires each lower-dimensional
field to be defined over its own stated affine image. It does not
preclude an arbitrary new algebraic query over the combined field
of all answers. In particular (1) does not claim independence of
a desired lower inverse from other arbitrary lower-dimensional
queries which could include that very inverse. No assertion on
which conjugation classes occur at real points follows solely
from the joint group.

## 5. Distinct fixed multipliers with one shared remainder

There is a further variant that uses the next coefficient of the
lower polynomial. Let $P$ be a general **uncentered** monic polynomial
of degree 32 and $R$ a general polynomial through degree 11. Fix any
monic divisors $D_i$ of degree 12, nonzero scalars $\mu_i$, and
constant remainders $\delta_i\in\Pi_{11}$. Form
$$
                      Y_i=D_iP+\mu_iR+\delta_i .                  \tag{3}
$$
If $(D_i,\mu_i)=(D_j,\mu_j)$, require $\delta_i-\delta_j\notin\Pi_2$.
The group over $\mathbb C(P,R)$ of the joint lower and all upper
splitting fields is $G_6\times G^r$. This includes arbitrary distinct
nonmonic multipliers in $D_i^{\rm raw}P+R$ by dividing each upper
output by its own leading coefficient. The full product remains
after specializing $R$ to a general complex or real constant, with
the algebraic group computed over the complex function field of $P$.
Additional independent finite algebraic data depending on $P$ alone
cannot lower the upper product either.

To prove the assertion use the affine isomorphism $(P,R)\leftrightarrow
Y_i$ for each $i$. Take a generating divisor of the $i$-th problem
with equation $f(Y_i^\circ)=0$, where $Y_i^\circ$ means the centered
monic output, and discard the four free rows when applying $f$.
Every possible branch component of the $j$-th problem is invariant
under changes in the centering translation of $Y_j$ at fixed
$Y_j^\circ$. This holds even for ramification from escaping flags,
since the splitting field is obtained by adjoining an independent
translation to the centered problem. We show the chosen generating
divisor fails this invariance.

Write $a_i=-[X^{43}]Y_i/44$, so $Y_i^\circ(X)=Y_i(X+a_i)$.
The difference $c=a_i-a_j$ is fixed by (3). Put $a=a_i$,
$Y=Y_i^\circ$, $Z=Y_j^\circ$, $\rho=\mu_i/\mu_j$,
$B=D_i-\rho D_j$ and $E_0=\delta_i-\rho\delta_j$. Then
$$
 \begin{aligned}
 Y(X)&=\rho Z(X+c)+B(X+a)Q(X)+E_0(X+a),\\
 Q(X)&=P(X+a)
      =[Z(X+c)/D_j(X+a)]_+=[Y(X)/D_i(X+a)]_+ .
 \end{aligned}
$$
Vary $a$ at fixed $Z$. Differentiate using the first expression
for the quotient, then use the second to express the resulting
vector field in the independent coordinates $(Y,a)$.
$$
 \partial_a Y(X)\big|_{Z}
   = B'(X+a)Q
    - B(X+a)\left[\frac{D_j'(X+a)}{D_j(X+a)}Q\right]_+
    + E_0'(X+a).                                                   \tag{4}
$$
This formula uses no inverse map at degree 44.

Suppose $B\ne0$ has degree $12-l$ and leading coefficient $b$,
$0\le l\le12$. In the first two terms the coefficient at $X^j$
has degree in $a$ at most $43-l-j$, with absent coefficients
interpreted as zero. This follows by descending monic division,
or by assigning both $X,a$ weight one in the Laurent division.
The top part is obtained by keeping just $Y=X^{44}$, both divisors
equal to $X^{12}$ and $B=bX^{12-l}$ in (4). In the last expression
$B$ is treated as the already computed difference. The resulting
first two terms together are the derivative with respect to $a$ of
$$
             b(X+a)^{12-l}\,[X^{44}/(X+a)^{12}]_+ .
$$
In particular the coefficient of $a^{40-l}$ at $X^3$ is
$$
 b(41-l)A_l,\qquad
 A_l=\sum_{j=0}^3(-1)^{32-j}\binom{43-j}{11}\binom{12-l}{3-j}.
$$
The thirteen integers $A_0,\ldots,A_{12}$ are
$$
\begin{gathered}
1018525648140,\ 746092122113,\ 526898078200,\ 355191512052,\\
225220419320,\ 131232795655,\ 67476636708,\ 28199938130,\\
7650695572,\ 76904685,\ -273438880,\ 847660528,\ -2311801440 .
\end{gathered}
$$
All are nonzero. No contribution from $E_0'$ reaches this power.
The vector field on the retained rows therefore has highest
$a$-coefficient precisely in the cubic direction. Since $f$ is
transverse to that direction at its general point, the derivative
of $f$ along (4) is nonzero for general independent $a$ over that
point. This contradicts invariance at fixed $Z$.

If $B=0$, then $\rho=1$ and the divisors agree. For a general
constant $a$ the translation $E_0(X+a)$ in the 39 retained
coordinates is nonzero since $E_0\notin\Pi_2$. For degree four
this uses the change of the cubic under translation. On the slice
of this fixed $a$ coincidence with a branch component of the other
query is excluded by the weighted-dilation argument of §1.

Finally the chosen generating divisor dominates the $P$-space
because the free cubic of $R$ is transverse. Thus it cannot lie
over a divisor of any lower data taken solely from $P$. This
yields the full product by the supported inertia argument of §1.
For specialization to general fixed $R$, note that the same
generating divisor dominates the $R$-space. At fixed $R$,
varying the cubic of $P$ affects a retained direction of the
centered upper output. With its centering translation fixed this
direction is a nonzero translate of $D_i X^3$, of degree 15.
The generic transversality follows from the nonzero derivative
in every fixed direction at each fixed centering translation.
The same base-extension and spreading argument as in §3 applies.
