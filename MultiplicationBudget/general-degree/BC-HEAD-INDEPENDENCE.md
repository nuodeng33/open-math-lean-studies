# Independence of the octic heads of B and C at a common target

Use the degree-32 centered monic slice, the B and C charts in
[POLAR-LIFT §1](POLAR-LIFT.md) and the inverse differentiation
argument of [SEVEN-HEAD-JETS](SEVEN-HEAD-JETS.md). Let the coefficients $Z_0,\ldots,Z_{30}$ be
algebraically independent over $\mathbb C$. Work in a common
algebraic closure of their function field and put
$$
         K_0=\mathbb C(Z_0,Z_1,Z_2,Z_4,Z_{24},\ldots,Z_{30}).
$$
For an inverse let $p=(u,v)=(H_6,H_5)$.

**Theorem.** For **every** B inverse and **every** C inverse of
this geometric generic target, the four entries
$(u_B,v_B,u_C,v_C)$ are algebraically independent over $K_0$.
In particular B and C cannot have the same $u$, or even the
same value of any fixed nonconstant rational function of the
two entries with coefficients in $K_0$. The two functions on
the two sides can be different, provided each is nonconstant.

For each fixed algebraic exclusion in these four entries, the
corresponding statement holds off a proper algebraic set of
targets. This does not require a real inverse of either history
to exist. On any real pair of regular branches outside appropriate
exceptions one can vary all four heads independently in an open
neighborhood while preserving the eleven fixed entries in $K_0$.
Indeed independence gives relative differential rank four, by
characteristic zero, and then the real submersion theorem applies.
One only needs to vary the 20 target rows $3,5,6,\ldots,23$.
The constraint concerns full inverses at the same target.

For a shared prefix with a degree-44 upper output $Y$,
$$
                      [L]=3[Y]-4[Z],\qquad [H]=3[Z]-2[Y]
$$
on logarithmic drops $2,3,5$, by the two head formulas.
Consequently two actual continuations of lower inverses in
different histories B and C cannot even have the same upper
coefficient $Y_{42}$ at a general common $Z$. Moreover the
two pairs $(Y_{42},Y_{41})$ of such continuations are
algebraically independent over $K_0$ at the geometric generic
point. The continuations may be selected separately. This
follows because their two top entries are invertible affine
functions of their own lower octic heads over $K_0$.

## 1. The full rank for B

Write $\iota(a)=a_1X^3+a_2X^5+a_3X^6$.
At the B inverse let $M$ be the $2\times3$ matrix of first
derivatives of $p$ on these rows, and $N$ its two symmetric
$3\times3$ second derivative matrices. Derivatives are taken
on the algebraic inverse. Then the twenty entries of
$(p,M,N)$ are algebraically independent over $K_0$.

For the proof take the square chart with prefix entries as in
CUBIC-LINE, and use
$$
  V_8=(H,X^4,X^2,X),\qquad W=(T,H,X^4,X^2,X,1),\qquad
  M_1=T+[z_{8:12}]_{V_8},\quad D=H+[z_{12:15}]_{(X^4,X^2,X)} .
$$
The second pair and output are
$$
  F=M_1D+[z_{15:20}]_{W\setminus 1},\quad
  G=T+[z_{20:25}]_{W\setminus T},\qquad
  Z=FG+[z_{25:31}]_W .
$$
This is the ordered monic B normalization. The total degree
in the parameters is at most six. The parameter-to-coefficient
map is square and dominant. Deleting a proper algebraic set of
this irreducible source loses at most a proper algebraic set
of targets.

[Exact check](bc_jet.py) and [replay](bc-jet-replay.txt).
Use Python 3.10 or later with assertions and the module
seven_head_jets in the same directory. This is a single integer rank check
modulo 1009. It uses the seed, interpolation, and low inverse
derivative formulas of SEVEN-HEAD-JETS §3, changing the chart
and its reverse derivative in the indicated routine. The
evaluation Jacobian on $0,\ldots,30$ has determinant 668.
The first 23 rows are those of $d,e,u,v,w=H_3$ and the
derivatives of all eighteen entries of $M,N$ in the source
coordinates. Their rank is 23. Appending the differentiated
output coefficients at $28,26,25,24,4,2,1,0$ gives determinant
253. For the degree bound, $T$ and $M_1$ have degree at most
two, $D$ has degree one, $F,G$ have degree at most three.
Thus the degree-six interpolation and the degree-ten
differential along quadratic paths used by the routine apply.

The first five entries can equivalently be replaced by
$u,v,Z_{30},Z_{29},Z_{27}$ by the invertible triangular
head identities $[Z]=3[H]+2[L]$. The rank proves the
claimed independence in characteristic zero. The ordered
source is irreducible, so it applies to every one of its
geometric generic inverse points. In contrast with the C
rank in SEVEN-HEAD-JETS, this B rank has no loss of two.

## 2. Equality of the heads is impossible

Suppose $p_B=p_C$ as elements of the common extension. Their
derivatives also agree, since derivations extend uniquely
through separable algebraic extensions. A C realization can
be varied along the direction $DL$, where $D$ is the
actual final octic. Change the inner correction by $L$.
Subtract the prefix readout $T=HL$ and remove the row 8
by the octic readout, and the four free entries by $E$.
The remaining direction is $\iota(a)$ with nonzero $a$.
Indeed $a$ is the reduced triple of $(D-H)L$ modulo
$H,E$, and the map from the nonconstant quartic
coefficients of $D-H$ to this triple has determinant $-h$,
nonzero at the generic point. Those coefficients are not
all zero. Along this whole line the C head is fixed, hence
$$
                       M a=0,\qquad N[a,a]=0 .
$$
These identities freeze the coefficients of $a$ when
differentiating at the point. But $M$ has rank two and its
kernel is a line defined over $K_0(M)$. Even one of the
second-derivative identities on this line contradicts
the independence in §1.

## 3. Distinct heads are independent

For completeness the two derivative constraints for distinct
heads from SEVEN-HEAD-JETS use only the rank on the B side.
The reduced octic line available on every branch has direction
$$
  D(p)=X^8+\iota(\rho(p)),\qquad
  \rho(p)=(w,v,u),\quad
  w=uv+(Z_{27}-Z_{30}Z_{29}+2de)/3 ,
$$
where $2d=Z_{30}-3u,\ 2e=Z_{29}-3v$.
This uses the fixed entries of $K_0$. For the two branches
put $a=\rho(p_C)-\rho(p_B)\ne0$.
Translation by the C direction fixes its own head and $K_0$.
For the B head its first two derivatives along this same line
are $M a$ and $N[a,a]-2M\rho_p M a$.
Indeed $Dp_B[D(p_B)]=0$ identically and the second derivative
along its own frozen readout line also vanishes. Differentiating
the first identity in direction $\iota(a)$ accounts for the
mixed term.

The two entries of $p_C$ are independent over $K_0$ by the
degree-32 rank in SEVEN-HEAD-JETS §§1,3. Indeed among the
eighteen derivative entries there are already two independent
linear constraints on the Hessians once the rank-two first
matrix is fixed, so the reported relative rank 18 requires both
head entries. If a relation exists, choose $P(p_B,p_C)=0$ with coefficients
in $K_0$ and $P_{p_B}\ne0$ by separability, clearing denominators
after taking a minimal polynomial relative to $K_0(p_C)$ and
any remaining transcendence basis in $p_B$.
Along the C line its first two derivatives give
$$
 P_{p_B} M a=0,\qquad
 P_{p_B}(N[a,a]-2 M\rho_p M a)+P_{p_B p_B}[M a,M a]=0 .
$$
The first is nontrivial linear in the six entries of $M$
over the two heads. For fixed $M$, the second gives a
nontrivial affine equation in the twelve entries of $N$.
Thus the total transcendence degree over $K_0$ is at most
$3+5+11=19$, whereas $(p_B,M,N)$ alone already gives twenty.
This proves the theorem.

The mixed argument uses no assertion about numerical counts
at a special target or about the existence of either real
history. In particular it cannot by itself certify full
real density.
