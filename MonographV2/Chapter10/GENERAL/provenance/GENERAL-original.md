# One component gives the full sign infimum at every fixed budget

**Status.** Classical proof in the raw real coefficient model. This
general argument has not been verified in Lean. The [four-product
calculation](FOUR.md) also identifies exactly which points survive at
that budget. Here a dense collection of open sets suffices.

## 1. Statement and quantifiers

Fix $m\ge0$. Use the [MF-01 program](../SignBudget/Lean/SignBudget/Model.lean)
with inputs $1,x$. Gate $i$ appends the product of two arbitrary real
linear combinations of the preceding registers. The readout is a real
linear combination of all registers. The [compiler](../SignBudget/Lean/SignBudget/Compiler.lean)
uses one such graph with all coefficient slots available, including
zero coefficients. Take its real coefficient space $P$ with the Euclidean
topology, its output map $f:P\to\mathbb R[x]_{\le 2^m}$ and
$L=\overline{f(P)}$ in polynomial coefficient space. Unused padding
coordinates are passive Euclidean factors.

A point lies in $O$ if the image of every neighborhood of it contains
a relative neighborhood of its output in $L$. Let
$R_f=\operatorname{int}_P O$, and let $M_f$ be the largest subset of
$P$ on which the restriction of $f$ is open into $L$. The latter exists
by taking the union of all such subsets. Indeed, the image of any
relatively open set in the union is the union of its images on the
individual subsets. We have $R_f\subseteq M_f\subseteq O$.

Write
$$
 \mathcal E_\delta(p)=\max_{\delta\le x\le 1}
       \max\{|p(x)-1|,\ |p(-x)+1|\},\qquad
 E(m,\delta)=\inf_{\theta\in P}\mathcal E_\delta(f(\theta)).
$$

**Theorem.** For every budget $m$ and every connected component $C$ of
$R_f$, $M_f$ or $O$,
$$
       \forall\,0<\delta<1,\qquad
       \inf_{\theta\in C}\mathcal E_\delta(f(\theta))=E(m,\delta).
       \tag{1}
$$
In fact one can fix an open path connected set $G_0\subset R_f$ before
learning the gap. For every $p\in L$ and every $\eta>0$ there exists
one $\theta\in G_0$ satisfying
$$
 \sup_{0<\delta<1}
 |\mathcal E_\delta(f(\theta))-\mathcal E_\delta(p)|<\eta .
 \tag{2}
$$
Every component in (1) contains such a set.

Here the weights in (2) depend on the reference polynomial and the
tolerance. The same weights approximate its entire error profile.
For each **fixed gap**, if a circuit meets a strict error threshold,
a circuit in the prescribed set meets it too. Choosing one set
for each budget preserves every minimum budget defined using a strict
threshold. In particular this applies to the errors of any collection
of direct, Chebyshev or lagged constructions at their respective budgets.
It gives no continuous selection of near-minimizers as a function of
$\delta$, no guarantee of attainment at a non-strict threshold, and
no bound on coefficient size. The component may contain paths whose
errors are large along the way. Nor does (2) imply that one fixed set
of weights meets infinitely many strict tests without a common margin.
For example, at one gate the polynomial $x$ meets the tests with bounds
$1-\delta+(1-\delta)^2$. If a quadratic meets all of them, passage
to the limit at $1$ forces the form $x+c(x^2-1)$. Its two errors at
$\pm\delta$ have maximum $1-\delta+|c|(1-\delta^2)$, which exceeds
the bound near $1$ whenever $c\ne0$.

For $m=0$ the readout onto linear polynomials is an open linear
surjection from a connected space, giving the result immediately.
For $m\ge1$ put $n_j=2^j$ and
$$
 \lambda=[x^{n_m}]p,\qquad
 B_\pm=\overline{\{p\in f(P):\ \pm[x^{n_m}]p>0\}}.
$$
We construct finitely many open path connected sets in $R_f$ with
dense union in $P$. Each has closed output $B_+$ or $B_-$. Section 7
uses sign symmetry to finish the proof.

## 2. Coordinates on the full-degree source

The set where $\lambda\ne0$ is open and dense in $P$. The coefficient
is a polynomial in the weights and repeated squaring makes it nonzero.
On this set each product doubles the preceding maximal degree and both
operands at gate $i$ have degree $n_{i-1}$. Otherwise the remaining
doublings would fall short. Record the $2m$ nonzero leading coefficients
of the operands separately, and divide each operand by its leading
coefficient for the following description.

For $m=1$, take the two normalized operands $x+c_\pm$. With their
scales and constants fixed, any quadratic with nonzero quadratic
coefficient can be read out using the basis of the three registers.
The three output coefficients and the two scales and two constants
are independent coordinates. Fixing the signs of the scales and
$\lambda$ gives the required open path connected sets.

Suppose $m\ge2$. Put
$$
        X=x+a,\qquad
        a=\frac{[x^{n_m-1}]p}{n_m\lambda}.
$$
Thus the coefficient at degree $n_m-1$ in $X$ vanishes. Denote the
register span after gate $j$ by $S_j$, with $S_0=\operatorname{span}(1,X)$.
Use the canonical monic basis
$$
 S_j=\mathbb R+V_j,\qquad V_j=\operatorname{span}(N_0,\ldots,N_j),
 \qquad N_0=X,\quad \deg N_k=n_k.
$$
Each $N_k$ has constant coefficient zero and zero coefficients at the
earlier degrees $n_\ell$ for $\ell<k$. To obtain $N_k$, normalize the
new register to be monic, then subtract its constant and its entries
at the earlier degrees using the preceding basis. More generally write
$$
 \operatorname{red}_j(W)
   =W-[X^0]W-\sum_{k=0}^j ([X^{n_k}]W)N_k .
$$
This linear reduction has kernel $S_j$. Constants and all coefficient
extractions below refer to the variable $X$.

One has $N_1=X^2$ and $N_2=X^4$. To see the second identity, the
coefficient one below the leading term of the normalized quartic is
doubled at each subsequent gate. For a gate $i\ge3$, adding a term of
degree at most $n_{i-2}$ to either normalized operand cannot affect its
coefficient at $n_{i-1}-1$. Older readout terms also cannot contribute
at degree $n_m-1$. Centering therefore forces the cubic coefficient of
the quartic to vanish, including when $m=2$.

Write the normalized operands at the first two gates as
$X+c_1^\pm$ and $X^2\pm bX+c_2^\pm$. For $3\le i\le m$ write them as
$$
       N_{i-1}+U_i\pm D_i+c_i^\pm,\qquad U_i,D_i\in V_{i-2}.
$$
The constants in a product affect only the preceding span. Consequently
$$
 N_i=\operatorname{red}_{i-1}\big((N_{i-1}+U_i)^2-D_i^2\big),
 \qquad p/\lambda=N_m+L_m,\quad L_m\in S_{m-1}. \tag{3}
$$

These formulas give coordinates on the entire full-degree source.
They consist of $\lambda,a$, the operand scales and constants, $b$,
the coefficients of the $U_i,D_i$ in the indicated bases, and those of
$L_m$. Conversely these data give the normalized operands, the actual
operands after scaling, and the readout. Expressing each of these in the
actual preceding register basis uses triangular changes with nonzero
pivots. The resulting polynomial has the prescribed centering by the
same doubling argument. Both coordinate changes are continuous and
semialgebraic. In particular the free choices above describe the original
raw coefficients, including the signs of the separate scales.

## 3. Recovering the preceding spaces from the output

For a polynomial of degree $n_m$ start with $F_m=p/\lambda$. For
$j=m,m-1,\ldots,3$ form the unique monic polynomial $F_{j-1}$ of
degree $n_{j-1}$ such that
$$
        F_j=F_{j-1}^2+R_j,\qquad \deg R_j<n_{j-1}. \tag{4}
$$
The coefficients of $F_{j-1}$ are recovered in descending order.
Matching each next coefficient of the square gives a linear equation
with coefficient two. All operations are continuous on $\lambda\ne0$.

For any raw computation, descending induction gives $F_j\in N_j+S_{j-1}$.
Indeed, if this holds for $F_j$, equation (3) writes $F_j$ as
$(N_{j-1}+U_j)^2-D_j^2$ plus a term of $S_{j-1}$. The correction to
the square has degree at most $n_{j-1}$. Thus (4) changes its monic
square root $N_{j-1}+U_j$ only by a constant $\beta_j$, half the
coefficient of the correction at that degree. In particular
$$
 F_{j-1}=N_{j-1}+U_j+\beta_j,\qquad
 R_j+D_j^2\in S_{j-1}. \tag{5}
$$

Hence all $N_j$ are known from the output. Start at $N_0,N_1,N_2$
and form $N_j=\operatorname{red}_{j-1}(F_j)$ in increasing order
for $j\ge3$. This also recovers $U_j$ from (5) and $L_m$ from (3).
For $m=2$ the construction already ends here. In general only the
$D_j$ still need to be chosen, apart from the passive scales, constants
and $b$.

Conversely, whenever $D_j\in V_{j-2}$ satisfy (5) with these recovered
data, they give a computation of $p$. Indeed $F_{j-1}$ differs from
$N_{j-1}+U_j$ by a constant. Subtracting their squares gives an element
of $S_{j-1}$. Equation (4) and the second part of (5) then reproduce
(3) gate by gate. This also shows why different choices in recovering
earlier products do not constrain later choices once the output is
fixed.

## 4. The third and fourth gates

For $m\ge3$ write
$$
 U_3=(A/2)X^2+(B/2)X,\qquad D_3=sX^2+tX .
$$
Expansion of (3) yields
$$
 F_3=X^8+AX^6+BX^5+(AB/2+\alpha)X^3+W,\qquad
 W\in S_2,\qquad \alpha=-2st .
$$
Thus $\alpha$ is known from the output. The product map has a continuous
local right inverse through every $(s,t)$. Hold a nonzero factor fixed,
or at the origin choose
$s'=\sqrt{|\alpha'|/2}$ and $t'=-\operatorname{sgn}(\alpha')s'$.
This settles the last inverse choice at $m=3$.

For $m\ge4$ write
$$
 D_4=e_4 X^4+(F+e_4 A/2)X^2+(G+e_4 B/2)X .
$$
By degree and (5), $R_4=e_4^2F_3-D_4^2+Q$ with $Q\in S_2$.
The nontrivial coefficients are
$$
 \begin{aligned}
 v&=[X^6]R_4=-2e_4F,\qquad w=[X^5]R_4=-2e_4G,\\
 z&=[X^3]R_4-(Aw+Bv)/2=\alpha e_4^2-2FG .
 \end{aligned}
$$
Also $[X^7]R_4=0$. Impose the open conditions
$$
          e_4\ne0,\qquad (st\ne0\ \text{or}\ FG\ne0). \tag{6}
$$
With the sign of $e_4$ fixed, $y=e_4^2>0$ solves
$$
              \alpha y^2-zy-vw/2=0 .
$$
Its discriminant $\Delta=z^2+2\alpha vw=(\alpha e_4^2+2FG)^2$
is nonnegative on the attainable set and hence on $L$ in this chart.
For $\alpha\ne0$ use $(z\pm\sqrt\Delta)/(2\alpha)$ with the sign
giving the prescribed root at the base point. This choice is continuous
even when the two roots coincide. At $\alpha=0$ condition (6) gives
$vw\ne0$ and $z\ne0$. Use $-vw/(z+\sigma\sqrt\Delta)$ with $\sigma$
the sign of $z$ at the base point. Its denominator stays nonzero nearby.
The root remains positive, and $F=-v/(2e_4)$, $G=-w/(2e_4)$ recover
the remaining data. These choices lift nearby outputs through the
original fourth gate, including at the double root.

## 5. A local inverse from the fifth gate onward

Fix $5\le i\le m$ and write
$$
 d=n_{i-3}\ge4,\qquad Y=F_{i-2},\qquad \deg Y=2d .
$$
Write $D_i=e_i N_{i-2}+\widetilde K$ with
$\widetilde K\in V_{i-3}$. By (5), up to a constant this is $e_iY+K$
where
$$
 K=\widetilde K-e_i U_{i-1}\in V_{i-3},\qquad T=e_i K .
$$
Adding a constant to $D_i$ changes its square by an element of $S_{i-1}$.
In $R_i+(e_iY+K)^2\in S_{i-1}$ substitute $Y^2=F_{i-1}-R_{i-1}$.
After removing $e_i^2 F_{i-1}$ the remainder has degree strictly less
than $4d=n_{i-1}$. It follows that
$$
        R_i+2YT-e_i^2 R_{i-1}+K^2\in S_{i-2}. \tag{7}
$$
In particular $R_i+2YT$ has degree at most $2d$. The polynomial $T$
is recovered by taking the quotient of $-R_i/2$ by the monic $Y$ and
deleting its constant. This is continuous by polynomial division, and
$T$ has zero constant by definition.

For this stage define the linear map
$$
 \pi_i(W)=\big([X^{d+2}], [X^{d+1}], [X^3]\big)
                \operatorname{red}_{i-2}(W) \in\mathbb R^3 .
$$
It kills $S_{i-2}$. Define two vectors determined by the output
$$
      A_i=\pi_i(R_{i-1}),\qquad B_i=\pi_i(T^2).
$$
Require
$$
       e_i\ne0,\qquad A_i,\ B_i\ \text{linearly independent}. \tag{8}
$$
Then (7) gives
$$
     \pi_i(R_i+2YT)=y A_i-y^{-1}B_i,\qquad y=e_i^2 .
$$
A nonzero two-by-two minor recovers $y$ uniquely as the first coordinate
of the solution in the columns $A_i,B_i$. Use that same minor nearby,
take the square root with the prescribed sign of $e_i$, and recover
$$
        D_i=e_i(Y-[X^0]Y)+T/e_i .
$$

These choices apply to nearby attainable outputs without any hypothesis
on their original lifts. In fact the recovered $T$ is independent of
the lift by (7), including when a lift has $e_i=0$. Independence in
(8) rules out such a lift since then $T=0$. All lifts therefore give
the same $y$ and one can choose either sign for $e_i$. Changing this sign
negates $D_i$ and preserves (5).

**Openness relative to the closure.** Fix a raw point with full degree
satisfying all applicable conditions (6) and (8). The preceding formulas
are continuous on a relative neighborhood of its output in $L$.
All chosen nonzero minors and denominators persist there, and all
chosen positive roots remain positive. The inverse of the product
$-2st$ at the origin and the fourth-gate formula at $\Delta=0$ were
checked separately in Section 4. On attainable outputs the recovered
coordinates satisfy (5) and reproduce the output by Section 3.
These are continuous identities, so they extend to that
whole relative neighborhood by density. In particular the recovered
polynomials belong to the required register spans there, as expressed
by the vanishing of their reductions. Keeping passive coordinates
fixed gives a continuous local right inverse through the chosen raw
point. The same applies for $m=2,3$ using only the relevant steps.
All the conditions on the raw point are open. Thus the entire set
specified this way lies in $R_f$.

## 6. Why the exclusions leave connected sets

In the coordinates of Section 2, fix the signs of $\lambda$, all
operand scales and all $e_i$ for $4\le i\le m$. Before the remaining
conditions in (6) and (8), this is an open convex set in the parameter
coordinates. The signs of the $e_i$ concern individual coefficients
of the $D_i$. Within this set the failure of (6) says $st=FG=0$.
It has codimension at least two, since $s,t,F,G$ are independent
coordinates after the indicated translations of the two lower entries
of $D_4$.

We check the same codimension bound for the independence test in
(8), for each $i\ge5$ separately. Regard all coordinates except
$D_{i-1}$ and the lower part $\widetilde K$ of $D_i$ as parameters.
Equivalently use the two free vectors
$$
 u=D_{i-1},\qquad v=K=\widetilde K-e_i U_{i-1}
 \quad\text{in}\quad V=V_{i-3}.
$$
The sign requirement on the top coefficient of $u$ is an open
restriction. The entire flag through $S_{i-2}$ is fixed when varying
this pair, by (3). The possible constant in $Y$ drops out of $K$.
For the quadratic map $\Phi:V\to\mathbb R^3$, $\Phi(w)=\pi_i(w^2)$,
equations (5) and (7) give
$$
                 A_i=-\Phi(u),\qquad B_i=e_i^2\Phi(v).
$$

**Two properties of $\Phi$.** Write $N=N_{i-3}$, monic of degree $d$,
and $w=a_0N+b_0X^2+c_0X+w_*$, where $w_*$ lies in the span of
$N_2,\ldots,N_{i-4}$, interpreted as zero if empty. It has degree at
most $d/2$.

1. The zero set of $\Phi$ has codimension at least two. For $a_0\ne0$,
   the entries of $\Phi$ at degrees $d+2,d+1$ solve successively for
   $b_0,c_0$ with diagonal coefficients $2a_0$. Indeed the reduction
   at these degrees only subtracts $a_0^2 N_{i-2}$, while the square
   of the lower part of $w$ has degree at most $d$. For $a_0=0$ the
   remaining third coordinate is a nonzero polynomial on that
   hyperplane. Its restriction to $w_*=0$ is $2b_0c_0$, since the
   reduction kills $X^2,X^4$ and leaves $X^3$ unchanged.
2. The differential has rank three outside a proper polynomial zero
   set. Restrict to $w_*=0$. Up to invertible linear operations on the
   three target coordinates, the three quadrics are
   $$
    2a_0b_0+A a_0^2,\qquad 2a_0c_0+B a_0^2,\qquad
    2b_0c_0+C a_0^2
   $$
   for real constants depending on the fixed flag. For the first two
   use the same triangular expansion as above. For the last subtract
   multiples of the first two to remove the terms $a_0 b_0,a_0 c_0$.
   The three-by-three Jacobian determinant has coefficient $-16$ at
   $a_0 b_0 c_0$. Hence the corresponding minor in all variables is
   a nonzero polynomial for every fixed flag.

**Dimension of dependent pairs.** Write $r=\dim V=i-2$.
Pairs for which either image vanishes have dimension at most $2r-2$
by property 1. Pairs for which both differentials have rank below
three have dimension at most $2r-2$ by property 2 applied separately
to the two variables. In the remaining case of dependence, exchange
$u,v$ if necessary so that the differential at $u$ is surjective.
Then for some $\tau\in\mathbb R$,
$$
                  \Phi(u)-\tau\Phi(v)=0 .
$$
These three equations have full differential rank in $u$. Their
solution set in $(u,v,\tau)$ has dimension $2r+1-3=2r-2$ locally.
Projection forgetting $\tau$ cannot increase this dimension.

For clarity, these bounds hold also with all the other coordinates
varying. One can use the semialgebraic dimension bound by the base
dimension plus the maximum fiber dimension. Here is a direct argument.
The triangular solves of property 1 use smooth coordinates on
$a_0\ne0$. A polynomial in a group of variables, nonzero as a polynomial
for every fixed value of the other parameters, has its zero set covered
locally in pieces by smooth hypersurfaces. At each zero choose a partial
derivative in that group of smallest order that is nonzero there. Its
order is positive. The derivative one order lower along one of those
directions vanishes there and has nonzero gradient in the group.
The corresponding regular pieces cover the zeros. Apply this on the
hyperplane $a_0=0$ in property 1 and separately in $u$ and $v$ in
property 2. In the latter case the two equations are independent since
the two groups are separate. The rank-three solve with $\tau$ also
works with the parameters varying. Thus, for total parameter dimension
$D$, each excluded set is covered by countably many smooth images of
dimension at most $D-2$, using ordinary local charts and projections.

Finally such exclusions leave a dense path connected complement inside
the open convex set. For a point $p_0$ of the complement, every endpoint
whose segment from $p_0$ hits an excluded point $z$ lies in the union
of rays $p_0+t(z-p_0)$, $t\ge1$. This union is covered by countably
many smooth images of dimension at most $D-1$, so has $D$-dimensional
measure zero. For example restrict each smooth parametrization to
compact cubes where it is Lipschitz and subdivide into small cubes.
The total enclosing $D$-volume tends to zero since the parameter
dimension is smaller than $D$. For two prescribed points of the
complement choose a third point in the convex set outside both
unions of rays. The two segments avoid every exclusion. This proves
path connectedness, and the same measure argument gives density.

## 7. Closed outputs and the sign target

Let $G_0$ denote any one of the open path connected sets just
constructed with all the specified signs fixed, and let $G$ denote
their finite union. The nonzero $e_i$ requirements exclude only
coordinate hyperplanes in the full-degree chart. Section 6 and the
density of the full-degree source therefore give $\overline G=P$.

For any full-degree computation of a prescribed sign of $\lambda$,
the operand scales can be given arbitrary signs while retaining the
same normalized data. One may independently negate any $D_i$ in (3)
without changing $N_i$ or any subsequent canonical basis. Thus all
nonzero $e_i$ can be given the prescribed signs as well. A vanishing
$e_i$ can be approached from its prescribed side. Using density inside
that sign choice shows
$$
       \overline{f(G_0)}=B_{\operatorname{sgn}(\lambda)} .
$$
This argument uses continuity of the full raw coefficient chart up
to $e_i=0$ with $\lambda\ne0$. It does not require bounded lifts of
output limits. The density of the full-degree source also gives
$L=B_+\cup B_-$.

Any connected component of any intermediate set $G\subseteq S\subseteq P$
contains a whole $G_0$. Indeed, each of its points lies in the closure
of at least one of the finitely many sets $G_0$. Adjoining that point
to the connected $G_0$ preserves connectedness within $S$. This applies
in particular to $R_f,M_f,O$. It also shows that the closed output of
each such component is one of $B_+,B_-,L$.

Since $m\ge1$, the top degree $2^m$ is even. The involution
$p(x)\mapsto-p(-x)$ exchanges $B_+$ and $B_-$ by changing the signs
of the input and readout. It preserves $\mathcal E_\delta$ for every
gap simultaneously. For $p\in L$ choose $q$ equal to $p$ or its image
under this involution so that $q\in\overline{f(G_0)}$. Approximate
$q$ by $f(\theta)$ from $G_0$ in coefficients. Uniformly in $\delta$,
$$
 |\mathcal E_\delta(f(\theta))-\mathcal E_\delta(p)|
 \le \|f(\theta)-q\|_{\infty,[-1,1]}
 \le \sum_{k=0}^{n_m}|[x^k](f(\theta)-q)|.
$$
This proves (2). Taking infima, and using $G_0\subseteq C\subseteq P$,
gives (1).

## 8. Applying the component statement to the three certificates

Fix $M$ and any component $C$ of the original robust locus. The
[threshold and rescaling lemmas](Lean/SignCompetition/Margins.lean)
give, for each $k$ with $6+8k\le M$, a number $a_k\in(0,1)$ such that
$$
  \operatorname{Certified}(M,k,\delta)\ \Longleftrightarrow\ a_k\le\delta,
  \qquad E(M,a_k)<\operatorname{accuracy}(k).
$$
Here $\operatorname{Certified}$ is exactly the disjunction of the three
sufficient conditions in [Routes](Lean/SignCompetition/Routes.lean).
Apply (1) at $a_k$. The inequality is strict, so some $\theta_k\in C$
has $\mathcal E_{a_k}(f(\theta_k))<\operatorname{accuracy}(k)$.
Nesting of the two bands gives that bound for all $\delta\ge a_k$.
There are finitely many affordable $k$. Thus one may fix the same
component for all of them and choose one point in it for each $k$,
including the rule $k=\lfloor (M-\operatorname{bestCost})/8\rfloor$.
This uses the classical result (1). The separate Lean theorem
[indexed_robust](Lean/SignCompetition/RouteSelection.lean) proves
robust membership for each index without requiring them all to be in
the same component.

The identity presentation of the original weights already permits
this choice. Consequently a loss attributed to one fixed component
cannot survive **every** continuous surjective presentation. An
individual presentation can create additional separations. The
[zero-budget example](Lean/SignCompetition/Artificial.lean) exhibits
that behavior even with properness and connected fibers. Neither
argument constructs a continuous path of pointwise optimizers as
$\delta$ varies.

