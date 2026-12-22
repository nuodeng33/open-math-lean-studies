# Proper realization of the minimum, including homotopy types

Let $P\subseteq\mathbb R^m$ be semialgebraic and let $f:P\to L$ be a
continuous semialgebraic map, with $L$ closed semialgebraic. For the
application take $L=\overline{f(P)}$. A map is open at a point if the image
of every neighborhood of the point contains a neighborhood of its image,
relative to the fixed target. Write $R_f$ for the interior in $P$ of the
set of points where $f$ is open. Thus $R_f$ is the largest relatively open
subset of $P$ on which $f$ restricts to an open map into $L$.

**Theorem.** Given any semialgebraic $M\subseteq P$ with $f|_M$ open into
$L$, there is a relatively closed semialgebraic
$Q\subseteq P\times[0,1]$ containing the zero section such that the
projection $q:Q\to P$ has compact interval fibers and

1. $Q^+=Q\cap\{s>0\}$ projects exactly onto $M$.
2. $fq|_{Q^+}$ is open into $L$.
3. The projection $Q^+\to M$ is a semialgebraic homotopy equivalence.
   In particular the part over each component is connected.

In particular $q$ is proper, with a continuous section, and $Q^+$ is an
open subset of $Q$ contained in $R_{fq}$. The projection even admits a
fiberwise strong deformation retraction to its section by scaling $s$
to zero. No local closedness of $M$ in $P$ is needed.

If $M$ is the largest subset on which $f$ restricts to an open map into
$L$, then $q(R_{fq})=M$, and $q$ induces a bijection of the connected
components, preserving their output sets exactly. Indeed $f$ is open on
$q(R_{fq})$ because the preimage in $R_{fq}$ of any relatively open subset
of that image is relatively open. Thus $q(R_{fq})\subseteq M$. Every
height-zero point in $R_{fq}$ is joined by its vertical interval to the
positive part over its image. The same argument applies to the largest
open restriction upstairs. Consequently both minima in the simultaneous
menu theorem in [STABLE-CORE](STABLE-CORE.md) are attained by a single **proper**
presentation, even if $M$ is not locally closed. Moreover in this case
the projections of $R_{fq}$ and $M_{fq}$ onto $M$ are semialgebraic
homotopy equivalences. This last assertion concerns the underlying
spaces. The homotopies need not preserve output values. The identification of
$M$ by Glaeser refinement uses the stabilization result of
[Sokantika and Thamrongthanyalak, §3.5](https://www.impan.pl/shop/publication/transaction/download/product/111298#page=5).

## 1. Two elementary uniform power estimates

Throughout, uniformity concerns exponents only. Thresholds for sufficiently small arguments may depend on the fixed parameters of a semialgebraic family.

For a semialgebraic family of subsets of $\mathbb R^b$ with empty-interior
fibers, each fiber lies in the zero set of a nonzero polynomial of degree
at most a common $D\ge1$. Indeed take a fixed quantifier-free description
in the coordinates and parameters, specialize the parameters, discard
identically zero polynomials and multiply the remaining polynomials.
Off their zero sets all signs are locally constant. The bound follows
by summing the degrees before specialization.

* If $m(t)\in[0,1]$ is a semialgebraic family of functions on $(0,1)$,
  apply the degree bound to the graphs in $(t,m)$. If $m(t)\to0$ then
  $m(t)\le t^{1/B}$ for all sufficiently small $t$, and if $m(t)>0$
  eventually then $m(t)\ge t^B$ eventually, with a common integer $B>D$.
  To see the lower estimate, a sequence $0<m<t^B$ as $t\downarrow0$
  would make the monomial with least $m$-exponent and then least
  $t$-exponent dominate all others in the graph equation. The upper
  estimate follows by exchanging coordinates.
* Suppose a semialgebraic family of positive vectors
  $(d_0,\ldots,d_\ell)$, $\ell\ge1$, has fibers of dimension at most
  $\ell$. For a common integer $B>D$ and each fixed parameter, every
  such vector with $d_0$ sufficiently small satisfies
  $d_{j-1}\le d_j^{1/B}$ for at least one $j\in\{1,\ldots,\ell\}$.
  Otherwise $d_i<d_{i-1}^B$ at all steps along a sequence $d_0\to0$.
  Take the monomial of the polynomial equation with least exponent
  vector in the order $d_\ell,d_{\ell-1},\ldots,d_0$. In comparison
  with this monomial, each other one has ratio tending to zero.
  Indeed at the largest differing index $i>0$ the ratio is bounded
  in absolute value by a fixed constant times $d_i/d_{i-1}^D$.
  For $i=0$ it is bounded by a constant times $d_0$. This contradicts
  the equation.

The second estimate allows us to avoid a boundary problem with a single
compact neighborhood. A lift close to the boundary of a compact piece
can belong to the same stratum just outside that piece.

## 2. The height and a local lifting assertion

By an ambient semialgebraic change of coordinates put $P$ in a
bounded cube, for instance by $x_i\mapsto x_i/(1+|x_i|)$.
Use [compatible semialgebraic triangulation, Theorem 2.6
(BCR 9.2.1)](https://josefer-ucm.github.io/articulos/tams3.pdf#page=4)
of the closed cube respecting $P,M,R_f$. We identify these sets
with unions of relative interiors in a finite complex $K$. This
does not require a triangulation of the map $f$. Use the barycentric
subdivision of $K$ with one coordinate $t_\sigma$ per nonempty
simplex $\sigma$ of $K$, realized inside a standard simplex.
The positive coordinates form a chain by inclusion. Its largest
simplex is the one whose relative interior contains the point in
the original complex.

Call $\sigma$ bad if its relative interior misses $M$. For each bad
simplex $\sigma$ use the index $i=\sigma$ and define
$$
     r_i(x)=\sum_{\tau\not\subseteq\sigma}t_\tau(x),
      \qquad h_i(x)=t_\sigma(x).
$$
These functions are continuous and semialgebraic on the whole closed
polyhedron. Each $h_i$ is 1-Lipschitz in the chosen coordinates.
A point lies outside $M$ iff some bad index has $r_i=0<h_i$.
Indeed this says exactly that the largest positive simplex is that
bad simplex. At $x\in M$ we have $r_i(x)=0\Rightarrow h_i(x)=0$.
For an integer $k\ge1$ put
$$
 Q_k=\{(x,s)\in P\times[0,1]: r_i(x)\ge s h_i(x)^k\ \text{for all }i\}.
$$
This is relatively closed, contains the zero section, has interval
fibers and has positive part projecting exactly onto $M$.

For $x\in M$ set $I(x)=\{i:r_i(x)=0\}$. We prove the following local
assertion with a single integer $k$ for all $x$. Given any neighborhood
$U$ of $x$ in the polyhedron, the set
$$
 f\{x'\in U\cap M: r_i(x')\ge h_i(x')^k\ \text{for all }i\in I(x)\}
 \tag{1}
$$
contains a neighborhood of $f(x)$ in $L$. Once (1) holds, it holds for
all larger $k$. If $\dim L=0$, the assertion is immediate. The case
$M=\varnothing$ requires nothing further.

We induct on the cardinality of $I(x)$, with exponents $k_a$ valid for
all cardinalities at most $a$. For $a=0$ take $k_0=1$, by the openness
of $f|_M$. Fix $a>0$, assume the assertion for $a-1$, and put $I=I(x)$
of size $a$. Take a ball about $x$ with closure contained in $U$ and so
small that $r_i>0$ on its closure for all $i\notin I$. Inside this ball
the closed set
$$
 C=|K|\cap\bigcap_{i\in I}\{r_i=h_i=0\}
$$
lies in $M$. Indeed at any point outside $M$ in this ball there is a
bad index with $r_i=0<h_i$, which necessarily belongs to $I$.

Let $\ell=\dim L\ge1$. Choose $\ell+1$ strictly increasing positive
radii $R_0,\ldots,R_\ell$ less than the ball radius and write
$$
 C_j=C\cap\overline B(x,R_j),\qquad d_j(y)=\operatorname{dist}(y,f(C_j)).
$$
All $C_j$ are compact and contain $x$. If $d_\ell(y)=0$ then $y$ already
has a lift satisfying (1). Otherwise every $d_j(y)$ is positive. The
distance vectors vary semialgebraically in $y\in L$ and their image has
dimension at most $\ell$. By §1, for $y$ close enough to $f(x)$ there
exists $1\le j\le\ell$ with
$$
 0<t=d_j(y),\qquad d_{j-1}(y)\le t^{1/B}.
 \tag{2}
$$
The exponent $B$ can be fixed for all $x$ and radii, since the distance
images form a semialgebraic family. There are only finitely many choices
of $I$.

We first obtain a uniform modulus for lifting from $C_{j-1}$. Let
$m(z)$ be the supremum of the truncated distances
$$
 \min(1,\operatorname{dist}(u,M\cap f^{-1}(y)))
 \quad (u\in C_{j-1},\ y\in L,\ \|f(u)-y\|\le z).
$$
Here distance to an empty fiber is infinite before truncation.
This semialgebraic function tends to zero. Otherwise a sequence of
witnesses has a subsequence $u\to u_*\in C_{j-1}$ with $y\to f(u_*)$,
contradicting openness on $M$ at $u_*$. By §1, $m(z)\le z^\beta$
eventually, for a common positive rational $\beta$ independent of $x$
and the radii. Put $\alpha=\beta/B$.

For each $j$ and small $t>0$, consider the compact shell
$$
 Y_{j,t}=\{y\in L:d_j(y)=t,\ d_{j-1}(y)\le t^{1/B}\}.
$$
Here compactness uses closedness of $L$ and compactness of $f(C_j)$.
Every $y$ in the shell has a lift $x'\in M$ within $2t^\alpha$ of some
$u\in C_{j-1}$, by choosing a nearest $f(u)$ and using the modulus.
For sufficiently small $t$ the lift lies strictly inside $B(x,R_j)$
and satisfies $h_i(x')<3t^\alpha$ for $i\in I$. All its active indices
are in $I$, and $I(x')$ is a **proper** subset of $I$, since otherwise
$x'\in C_j$ would give $d_j(y)=0$.

Choose a neighborhood of $x'$ preserving the two strict inequalities
just obtained and a positive lower bound $c_y\le1$ on $r_i$ for
$i\in I\setminus I(x')$. Applying the inductive assertion at $x'$ in
that neighborhood, all targets near $y$ have a lift $v\in M$ with
$$
 \|v-x\|<R_j,\qquad h_i(v)<3t^\alpha,\qquad
 r_i(v)\ge c_y h_i(v)^{k_{a-1}}\quad(i\in I).
 \tag{3}
$$
By a finite cover of $Y_{j,t}$ one constant works for the entire shell.
To keep semialgebraic dependence, take $c(t)$ to be half the supremum
of constants in $[0,1]$ for which every $y$ in the shell has a lift as
in (3), including $0$ in the set of candidates. For small $t$ this is
positive and admissible, also for an empty shell. Section 1 gives a
common integer $D'$ such that $c(t)\ge t^{D'}$ eventually. All parameters
here, including $x$ and the radii, enter a fixed semialgebraic formula
once $k_{a-1}$ has been chosen.

Take $k_a$ with $\alpha(k_a-k_{a-1})>D'$. Then for sufficiently small $t$
$$
 h_i(v)^{k_a-k_{a-1}}\le(3t^\alpha)^{k_a-k_{a-1}}
                  \le t^{D'}\le c(t).
$$
Thus (3) gives (1). The thresholds can be chosen simultaneously for the
finitely many $j$ at fixed $x$ and radii, and $t\le\|y-f(x)\|$. This
finishes the induction.

## 3. Openness and connected components

Fix $k$ as in (1). At $(x,s)\in Q_k$ with $s>0$, take a product
neighborhood and choose $s'$ slightly below $s$ in its vertical factor,
still positive. For all $i\notin I(x)$ one has
$r_i(x)>s'h_i(x)^k$. Shrink the horizontal neighborhood so these strict
inequalities persist. By (1) all nearby targets lift in that neighborhood
with every remaining inequality satisfied at height $s'$. This proves
openness on the entire positive part.

## 4. Deforming the realizing presentation

Let $K_M$ be the subcomplex of the subdivision spanned by the good
vertices, meaning those corresponding to simplices with relative
interior in $M$. On $M$ multiply the bad barycentric coordinates by
$1-t$ for $0\le t\le1$, leave the good ones alone and normalize the
sum to one. The largest simplex stays positive and remains the largest.
Thus membership in each of the original marked subsets is preserved.
This is a strong deformation retraction onto $|K_M|$.

Let $D$ be the normalizing sum before division and put
$\gamma=(1-t)/D\in[0,1]$. For each bad simplex $h'_i=\gamma h_i$
after the change and $r'_i\ge\gamma r_i$. Consequently
$$
            r'_i\ge\gamma s h_i^k\ge s(h'_i)^k .
$$
Thus one may perform the same deformation on $Q_k^+$ keeping height
fixed, then move vertically to height one over the good subcomplex,
where all $h_i=0$. This is a strong deformation retraction onto
$|K_M|\times\{1\}$ commuting with the base deformation during the
first stage. It proves the asserted homotopy equivalence and the
component claim.

Now assume $M=M_f$ is the largest open restriction. At height zero
a point is open for $fq$ iff its image under $q$ is open for $f$.
Use continuity of $q$ in one direction and the zero section in the
other. Since the positive part is open with open output, we get
$$
 R_{fq}=Q_k^+\cup(R_f\times\{0\}),\qquad M_{fq}=q^{-1}(M).
$$
For the second equality the inclusion into the right-hand side
follows from maximality downstairs. On its preimage use the positive
part and the whole zero section over $M$ to check openness. The same
two-stage deformation applies to both sets. At height zero it preserves
$R_f$ in the first case by the choice of the original triangulation.
Every sufficiently large $k$ therefore gives all three equivalences.
Properness follows from relative closedness in $P\times[0,1]$.
Transporting back through the triangulation and ambient coordinates
gives the claimed presentation in the original coordinates. $\square$

The proof uses real semialgebraic power bounds. It does not assume
a power modulus for arbitrary continuous maps and does not extend by
this argument to every o-minimal structure.
