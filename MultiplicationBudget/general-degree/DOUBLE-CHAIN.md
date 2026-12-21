# Splitting a final chain of products with two uses

Fix the real space V available before h more products, with $h\ge2$.
It contains $1,X$. Let $d=\max\deg V$, let $P_j=\mathbb R[X]_{\le j}$
and write $V^2$ for the linear span of products of members of V.
All membership conditions below are for the entire polynomial.
We write congruences modulo vector spaces.

## 1. When the chain is forced

A chain starts with a product of degree $e>d$ from V. Each subsequent
gate uses the newest direction in **both** inputs. If $V_i$ is the span
after i new gates, each step then adds one dimension and its new pivot
has degree $d_i=2^{i-1}e$. Suppose the final target uses the last gate,
so $r=d_h$ is its degree.

Whenever a target of degree
$$
                        r>3\cdot 2^{h-2}d                           \tag{1}
$$
can be realized with at most h new products, this chain is forced.
Indeed the highest degree after j gates is at most $2^j d$.
If the first gate does not exceed d the final bound is $2^{h-1}d$.
At a later first failure at position $i\ge2$, the two possible
incoming degrees are bounded by $2^{i-1}d$ and $2^{i-2}d$ after
ordering. This gives at most $3\cdot 2^{h-2}d$ after the remaining
doublings. A missing gate or unused final product also gives at most
$2^{h-1}d$. In the successful chain the highest coordinate cannot
cancel against any older direction. The first degree must be an
integer $e=r/2^{h-1}\le2d$ and a sum of two old positive pivots.

At equality in (1) the chain test below remains valid for that
particular architecture but another architecture is possible.
For example, from a degree-d monomial compute $X^{2d}$, multiply
it by $X^d$, and take $h-2$ successive squares. More generally if
the first failure is i, equality at every bound forces all earlier
gates to double the highest degree, that gate to have input degrees
$2^{i-1}d,2^{i-2}d$, and all subsequent gates to double. This exhausts
the extra degree patterns at equality. Linear combinations of all
older high directions are permitted throughout.

## 2. The known roots and the one unknown tail

Assume $d<e\le 2d$ and $r=2^{h-1}e$.
Write $Y=y/y_r$ for the target made monic. Roots are formal Laurent
series at infinity with monic leading term. They exist uniquely over
the reals by descending coefficient comparison. Set
$$
       K_j=[Y^{1/2^{h-j}}]_+\quad(2\le j\le h),\qquad K_h=Y,
       \qquad s=2d-e,\qquad H=[Y^{1/2^{h-1}}]_{>s}.
$$
Here $[\,]_+$ retains the constant as well as all positive powers.
Try a polynomial $L\in P_s$ and put
$$
         K_1=H+L,\qquad V_j=V+\langle K_1,\ldots,K_j\rangle ,
                        \quad V_0=V.
$$
One can first require $H+L\in V^2$, a linear condition.

**Chain criterion.** Such a chain exists if and only if some L
satisfies the following independent tests at its fixed value:
$$
 \begin{aligned}
  &FG\equiv K_1\pmod{V},                  &&F,G\in V,\\
  &D_2^2\equiv K_1^2-K_2\pmod V,           &&D_2\in V,\\
  &D_j^2\equiv K_{j-1}^2-K_j\pmod{V_{j-1}},\quad
                                           &&D_j\in V_{j-2}\quad(3\le j\le h).
 \end{aligned}                                                       \tag{2}
$$
The choices of $F,G,D_j$ need no additional compatibility constraints.
In the first line all constants in the two factors can be omitted,
since they contribute only old readouts. Likewise each square root
$D_j$ can be required to have zero constant term.
Each of these tests is a single affine matrix fiber with the inertia
condition of [two-product elimination](TWO-PRODUCT-ELIMINATION.md#3-an-alternative-elimination-by-real-quadratic-forms). The product requires both
inertia indices at most one; the square requires positive semidefinite
rank at most one.

### Why Laurent truncation works

For a monic polynomial P of positive even degree $2m$ and a monic
degree-m polynomial Z,
$$
                    \deg(Z-\sqrt P)=\deg(Z^2-P)-m,                  \tag{3}
$$
using degree $-\infty$ at zero. The same calculation holds for
monic Laurent series with the indicated leading terms. In particular,
replacing a monic series of degree $2m$ by its polynomial part changes
the square root by degree at most $-1-m$. Consequently repeated
square roots, taking the polynomial part after each step, give the
same polynomial parts as the roots directly from Y. For $j\ge3$
one has
$$
                    K_{j-1}=[\sqrt{K_j}]_+,\qquad
                    \deg(K_{j-1}^2-K_j)<d_{j-1}.                   \tag{4}
$$
Also $H=[\sqrt{K_2}]_{>s}$. Here (4) makes no assertion at $j=2$
about the constant or lower coefficients of the unknown $K_1$.

### Necessity

Use the actual spaces of a chain, initially with $K_h=Y$ as the
last representative. At a step $j\ge2$ suppose $K_j$ is known to
be a monic representative of the actual top line modulo the preceding
space. Let B be any monic representative at stage $j-1$.
The two inputs normalized by their leading coefficients have the form
$B+R$ and $B+S$ for arbitrary $R,S$ in the actual $V_{j-2}$.
The free readout on B can be absorbed into their mean by completing
the square. Explicitly, adding $\theta B+C$ to their product, with
$C\in V_{j-2}$, gives
$$
      K_j=Z^2-D_j^2+C',\qquad
      Z=B+(R+S+\theta)/2,\qquad D_j=(R-S)/2,\qquad C'\in V_{j-2}.
                                                                    \tag{5}
$$
Indeed $C'=C-\theta(R+S)/2-\theta^2/4$.
All the available lower directions, not only the preceding one,
may occur in $R,S,C$.

For $j\ge3$ the degree of $D_j^2-C'$ is at most
$2d_{j-2}=d_{j-1}$. By (3) and (4), Z differs from $K_{j-1}$
only by a constant. Thus $K_{j-1}$ is an actual representative,
and replacing Z by it costs only an element of $V_{j-1}$ in the
congruence. This accounts for the full modulus in the third line
of (2), including the term at the most recent older degree.
Iterate down to $j=2$. At that step the degree bound is $2d$
instead of $d_1$, so (3) gives $Z=H+L$ with $L\in P_s$.
Choose this Z as $K_1$. The remainder $C'$ in (5) is now in V,
giving the smaller modulus in the second line of (2).
The first line holds by the first product after absorbing its leading
scalar in one input.

### Sufficiency

Form $FG$ and obtain $K_1$ for free. For $j=2,\ldots,h$ multiply
$K_{j-1}-D_j$ and $K_{j-1}+D_j$ and add the permitted free readout
from (2). This gives $K_j$ and hence exactly the prescribed next
space by the strict increase in degrees. The output $y_r K_h$ is
the target. The same argument works for $D_j=0$.

## 3. Tail reduction, including nontrivial kernels

Suppose $P_{2s}\subseteq V$. Then L can be eliminated completely.
Use $K_1=H$ for the first and third lines, and replace the second
line by
$$
             D_2^2\equiv H^2-K_2\pmod{V+H P_s}.                      \tag{6}
$$
Indeed $L,L^2\in V$ and $2HL$ ranges over $HP_s$.
Every $V_j$ is unchanged when H is replaced by $H+L$, so the later
square tests, including $D_3\in V_1$, are independent of L as well.
This applies in particular to $e=2d$ and to $e=2d-1$ when $X^2\in V$.

More generally set $U=V\cap P_s$ and split
$P_s=U\oplus U'$ linearly. For a fixed $L'\in U'$ the first
and all subsequent tests beyond the second can be performed with
$K_1=H+L'$. Only the second test depends on $u\in U$ through
$2(H+L')u+u^2$. It can be reduced to one rank condition without
keeping u as a separate variable: write
$Z_0=H+L'$ and use the symmetric rank-one positive matrix on
$(1,u,D_2)$ whose first diagonal entry is one. The congruence
$D_2^2-2Z_0 u-u^2\equiv Z_0^2-K_2\pmod V$ is linear in its entries.
The converse is exact by extracting the real rank-one vector with
first coordinate one. This leaves only $s+1-\dim U$ unlifted scalar
tail coordinates. It makes no assertion about a reduction in total
matrix variables.

## 4. A general high-coefficient obstruction

Let the final two products double the current highest degree d twice,
and let M be the second largest old pivot (zero is allowed).
For any such output of degree $4d$, put $J=[\sqrt{Y}]_+$.
Then
$$
                       \deg(J^2-Y)\le d+M .                          \tag{7}
$$
Indeed J belongs to $V^2$ by (2) with $e=2d$, where the tail is a
constant. Thus $J^2-Y$ is in $V^2$ by the second line there and the
constant shift. It has degree $<2d$ by (3). For any monic degree-d
member Q, write $V=\langle Q\rangle\oplus V_M$,
$V_M=V\cap P_M$. Products of two older vectors are in
$\langle Q^2\rangle+Q V_M+V_M^2$. The coefficient on $Q^2$
must vanish for a member of degree strictly below $2d$, giving (7).

The $d-M-1$ coefficients just forced to vanish at degrees
$d+M+1,\ldots,2d-1$ are independent polynomial conditions on monic
targets. Indeed J uses only degrees $2d$ and above of Y, so each
condition is affine in its own low coefficient with slope $-1$.
These conditions persist in the fixed-degree Euclidean closure.
For a chain of length $h\ge3$ apply (7) with the space just before
its last two gates. The top two degrees there are $e,d$ if $h=3$
and $2^{h-3}e,2^{h-4}e$ otherwise.

For example, whenever $r>6d$ after a fixed old space and three
available products, the only candidate chain has $e=r/4>3d/2$.
For $d\ge2$ this gives $e-d\ge2$, so its image is contained in a
proper closed algebraic subset. No generic regular point is possible
at this degree from such prefixes. For $h\ge4$ and $r>3\cdot 2^{h-2}d$,
the same conclusion follows from the gap between the two previous
degrees. In both cases the obstruction is independent of the other
coefficients of the old space.

The identities and feasibility tests above concern an individual
chain or a forced chain. A failure excludes the full model only after
the other possible prefix spaces and degree patterns have been considered.
