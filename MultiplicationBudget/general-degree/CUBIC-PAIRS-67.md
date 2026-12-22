# Two arbitrary cubic-layer coefficients and entire real lines

Use either $(m,n,k,s)=(6,32,8,3)$ or $(7,44,11,4)$ and set $d=k-2$.
All conclusions use only the indicated budget. Work with real
polynomials of ordinary degree exactly $n$, centered and monic. Set
$$
 Q=X^4+aX^2+bX+c,\qquad E=\langle1,X,X^2,X^4\rangle .
$$

**Examples.** For every compact set of $(a,b,c)$ there is $\epsilon>0$
such that for $0<|\theta|<\epsilon$, all $e\in E$ and **every**
$\lambda\in\mathbb R$ the following have regular exact programs:
$$
 \begin{array}{ll}
 6:& Q^8+\theta^3 X^3(3Q^6+Q^4)+\lambda X^3+e,\\
 6:& Q^8+\theta^3 X^3(3Q^6+3Q^2)+\lambda X^3+e,\\
 7:& Q^{11}+\theta^3 X^3(4Q^9+Q^i)+\lambda X^3+e,\quad 1\le i\le8 .
 \end{array}
$$
In the first two lines the [two restricted limits](QUARTIC-WINDOWS-32.md)
simultaneously miss, respectively,
$0<\lambda/\theta^3<\kappa$ with $\kappa=0.0757312606859426\ldots$,
and $2<\lambda/\theta^3\le3\sqrt3-2$. The actual six-product B
programs cover both entire lines, including those intervals and
both endpoints. This is a separation within a single budget.

## 1. A uniform test for an ordinary polynomial

Use the quartic basis, taking congruences modulo the free readout $E$.
For this first test suppose
$$
 Y=Q^k+\sum_{i=2}^{k-2} P_i Q^i
   +\sum_{i=1}^{k-2}(A_iX+B_iX^2)Q^i
   +\theta^3 X^3\left(sQ^d+\sum_{h=1}^d u_h Q^{d-h}\right)
 \pmod E,\qquad \theta\ne0.
 \tag{1}
$$
The unique choice of $Q$ matching the top three available slots always
gives this form when the next coefficient $\Delta$ is nonzero,
with $\theta^3=\Delta/s$. See the first display of
[QUARTIC-DENSITY-67](QUARTIC-DENSITY-67.md).
Let $N=\max_{1\le h\le d}|u_h|^{1/h}>0$, $f=\theta N^{-2/3}$.
There is an absolute $\delta>0$ per budget for which the following
conditions suffice for a regular exact program:
$$
 \begin{gathered}
 \max\{|f|^4 N,\ |a f^2|,\ |b f^3|,\ |c f^4|\}<\delta,\\
 \max_i\{|P_i|N^{i-k},\ |A_i/f|N^{i-k},\
                       |B_i/f^2|N^{i-k}\}<\delta,\\
 \#\{h:|u_h|/N^h\ge\delta\}\ \le 2 .
 \end{gathered}                                                      \tag{2}
$$
Take $\delta<1$. In particular if the first two bounds hold,
**any missed polynomial must have at least three significant
normalized lower coefficients in this layer**. This only concerns
the stated regime. In general the first two bounds can fail.

Indeed set $Z=Q/N,\ U=fX$ and divide the target by $N^k$. Then
$$
 U^4=f^4 N Z-a f^2 U^2-b f^3 U-c f^4 .
$$
The first bound makes the table close to $U^4=0$. In the new
coordinates the missing top slots give $D_2=D_3=0,D_5=s$.
The last two bounds put the normalized target within $\delta$
in the active slots of the following compact family of limits:
$$
 Z^k+U^3(sZ^d+u Z^{d-h}+v Z^{d-l}),\qquad
 1\le h<l\le d,\quad \max(|u|,|v|)=1.                                \tag{3}
$$
There are **15** pairs for six products and **36** for seven.
Section 4 proves a regular inverse with strict guards everywhere
on the corresponding square boundaries. The physical tables and
gate formulas are precisely those of [QUARTIC-POWERS-67](QUARTIC-POWERS-67.md)
with the three upper slots as parameters. The implicit function
theorem and compactness give (2). Keep both scales fixed for each
local inverse. The four free readouts, leading coefficient and input
translation restore all the omitted coordinates. No terms above $n$
are discarded. In particular the size conditions in (2) are sufficient
without a limiting sequence of polynomials.

If at most two $u_h$ are nonzero, and $N\ge N_0>0$, (2) allows
arbitrary magnitudes of these two entries, uniformly for small
$|\theta|$, bounded $Q$, and small $P_i,A_i/\theta,B_i/\theta^2$.
Indeed all powers of $N$ left in the upper bounds are negative,
including $i-k+4/3\le-2/3$. This proves the examples. When one
entry is zero one may still choose any unused second index.

## 2. One small perturbation, followed by an unrestricted cubic readout

Fix $Q$. For $P\in\Pi_{n-2}$ write $p_h$ for its coefficient of
$X^3Q^{d-h}$, $0\le h\le d$. Suppose $p_0\ne0$ and among
$p_1,\ldots,p_{d-1}$ **one or two** are nonzero. All other coordinates
are unrestricted, including $p_d$. There is an open neighborhood
of $P$ in $\Pi_{n-2}$ and an $r_0>0$ such that
$$
          Q^k+rP'+\lambda X^3+e
       \quad(0<|r|<r_0,\quad\lambda\in\mathbb R,\quad e\in E)           \tag{4}
$$
has a regular exact program for every $P'$ in that neighborhood.
The parameters can depend on the entire target. In the two-entry
case there are three freely moving lower slots including $\lambda$.
The proof does not require a three-coordinate certificate.

Here and in §3 one technical adjustment is important. Absorb
$r p_d'$ into $\lambda$, and remove $e$ throughout. Make the
unique top-slot match $\widehat Q$ of (1). It differs from $Q$
by $O(r)$ independently of $\lambda$. The new cubic coefficients
are $r p_h'+O(r^2)$ up to the removed constant, to which $\lambda$
is added exactly. To verify this, the first variation of
$\widehat Q^k$ is $k Q^{k-1}$ times a polynomial of degree at most
two. There is no cubic layer. The coordinate change for the residual
term $rP'$ costs $O(r^2)$. Changing the quartic does not affect the
coordinates of $X^3$ or the readout space. All remaining nonfree
coefficients are $O(r)$, with no slots of index $i=k-1$ left.
This adjustment avoids a growing second-layer entry at that index
when $N$ is unbounded.

If (4) fails, take $P'\to P,\ r\to0$ and extract a subsequence
of the adjusted $\lambda/r$ in the extended real line.

* At limit zero $N$ has a positive finite limit and only the stated
  entries survive after normalization. Apply (2).
* At a finite nonzero limit the remainder modulo the original $Q$
  has cubic coefficient exactly $\lambda$ and the perturbation is
  $O(|r|)$ after omitting $E$. Apply [the cubic remainder test](QUARTIC-POWERS-67.md),
  whose power on $|\lambda|$ is strictly below one, also at $Q=X^4$.
* At infinite magnitude $N\to\infty$, and only the lowest cubic
  slot survives among the lower slots. The first two bounds of (2)
  tend to zero since $|\theta|\asymp |r|^{1/3}$ and all the powers
  of $N$ there are negative. Again (2) applies.

This contradiction proves uniformity in (4). When just one of the
nonconstant lower entries is specified, (2) alone treats even the
finite nonzero ratio. This case is uniform on compact sets of $Q$,
allowing passage through $X^4$, provided the direction coordinates
are taken in the moving quartic basis and stay in a compact set
satisfying the hypotheses. For the two-entry case the proof gives
uniformity away from $X^4$ on compact sets, and separately at $X^4$.

## 3. Quantitative versions on linear slices

Use any fixed bounded coefficient box with interior on the specified
direction coordinates (or its unit ball). Measures below are fractions
in that box. Constants can depend on it and $Q$. Put $r>0$ and
$$
                L=3k-7,\qquad
 \alpha=\begin{cases}
          1/(k-1),&Q\ne X^4,\\
          2/(n-5),&Q=X^4 .
        \end{cases}
$$
The following estimates concern the limit $r\downarrow0$.

**Two selected slots.** Allow just $p_h,p_l$ below $p_0$ to
vary in the cubic layer, $1\le h<l\le d$. Keep all the other
layers free. The fraction for which $Q^k+rP$ lacks a regular
program is at most
$$
 O\left(r^{\min((h+l)/L,\ \gamma_h)}\right),\qquad
 \gamma_h=\begin{cases}1& h=1,2,\\h/(2h-2)&h>2 .\end{cases}          \tag{5}
$$
If $l=d$, the same estimate with exponent $h/L$ holds for the
fraction of bases $P$ for which **some** $\lambda\in\mathbb R$
in (4) fails. In (5) with $l=d$ and no extra $\lambda$, retain
$p_d$ in the coordinates instead of absorbing it. In the version
with the entire line the value of $p_d$ is immaterial.

To check these claims set $a_*=|p_0|$, discarding $a_*<Cr$
for a large fixed constant C. With $\widehat Q$ as above,
$|\theta|\asymp(ra_*)^{1/3}$. First suppose $N\le1$.
All the smallness conditions of (2) follow if
$$
                       a_*^2 N^L\ge C_1 r .                          \tag{6}
$$
Indeed the largest second-layer bound is a constant times
$(r/(a_*^2N^{3k-7}))^{1/3}$, using $i\ge1$. Cubing the analogous
first-layer bound gives $O(r^2/(a_*N^{3k-5}))$, controlled by (6).
The pure row bound is $O(r N^{2-k})$. The terms of the table are
small by $|f|^3=O(ra_* N^{-2})$. The lower cubic errors have
normalized sizes $O(r/(a_*N^d))$. These bounds are small for
$C_1$ large, uniformly on the box. If (6) fails (including $N=0$),
then for $i=h,l$
$$
         |p_i|\lesssim r+a_* (r/a_*^2)^{i/L}.
$$
The $r$ term is absorbed since $2i<L$ and $a_*\ge Cr$.
Integrating the product of the two widths over bounded $a_*$
gives $O(r^{(h+l)/L})$. For the whole line retain just the
width at $i=h$. This gives $O(r^{h/L})$.

For $N\ge1$ the respective worst powers of N for the first and
second layer are $-4/3,-2/3$. Thus $a_*^2N^2\ge C_2r$ suffices,
with the independent cubic errors bounded by $O(r/a_*)$.
Otherwise $a_*\lesssim\sqrt r$ and
$$
           |p_h|\lesssim r+r^{h/2}a_*^{1-h}.
$$
Integrating the smaller of the box width and this bound gives
$O(r)$ for $h=1$, $O(r\log(1/r))$ for $h=2$ and
$O(r^{h/(2h-2)})$ otherwise, by cutting at
$a_*=r^{h/(2h-2)}$ for $h>2$. The logarithm is harmless since
$(h+l)/L<1$. For $l=d$ this bound on $|p_h|$ is independent of
the extra $\lambda$.

**Two selected nonconstant slots and the whole cubic line.**
Suppose $h<l<d$, allowing also $p_d$ in the base and all other
layers. The fraction failing anywhere on the line (4) is
$$
                          O(r^{\alpha(h+l)/d}).                      \tag{7}
$$
Here is the additional argument. Discard $a_*\le r^{2\alpha}$,
which costs no more than (7). The adjusted $\lambda$ can be
arbitrary. For
$C_3 r^{1+\alpha}\le|\lambda|\le c_0$ use the cubic remainder
test with the original $Q$. Its condition follows from
$r_Q\lesssim r+|\lambda|$ by choosing $C_3$ large and $c_0>0$
small. For $|\lambda|\ge c_0$ we have $N\gtrsim(ra_*)^{-1/d}$,
so the second normalized entry at $l$ has size at most
$$
             O(r^{l/d}a_*^{l/d-1})=o(1),
$$
since $l\ge2$ and $2\alpha<2/(d-2)$. Only $h,d$ need be kept
and $a_*^2\gg r$ with ratio tending to infinity. Hence (2) applies.

For $|\lambda|<C_3r^{1+\alpha}$ the extra normalized slot can be
discarded provided $a_*N^d\ge C_4r^\alpha$, independently of its
sign. Apply (6) or its $N\ge1$ version to the other two slots.
Their exceptional regions already have the bounds used in (5),
with exponents strictly larger than that of (7). Finally
$a_*N^d<C_4r^\alpha$ forces, simultaneously,
$$
        |p_i|\lesssim r+r^{\alpha i/d}a_*^{1-i/d},\qquad i=h,l .
$$
This gives (7) even after union over the entire real line, since
these inequalities involve only the base coordinates.

All assertions on these slices use Lebesgue measure in the indicated
linear subspace. The conditions on $p_i$ are independent in the
quartic basis. Applying the box bounds to a containing box also
proves the claims for a ball. These results do not assert that
all polynomials in any ordinary neighborhood are covered.

## 4. Independent checks on all edges

The [script](cubic_pairs.py) reads [six-product data](cubic-pairs32.txt)
or [seven-product data](cubic-pairs44.txt). For the lower layer at
index h the ordinary slot is $4(d-h)+3$. The code enumerates every
unordered pair in $3,7,\ldots,n-9$. A line consists of two slots
in decreasing order, a signed fixed slot with value $+1$ or $-1$,
a left endpoint and positive length in units of $2^{-18}$ for the
other coordinate, followed by $n-7$ proposed center coordinates in
units of $2^{-48}$ with the unused sixth entry zero. The intervals
on each of the four edges start at $-1$, meet at equal endpoints,
and end at $1$.

Use exactly the multiplication maps and strict inequalities in
[NIL-GRADES-CHECK](NIL-GRADES-CHECK.md). That calculation used
groups chosen by equal weights. Here all pairs are required, even
when the weights differ. The first pass uses a compiled fixed-point
implementation with overflow traps. The second uses arbitrary-size
integer arithmetic, its own derivative evaluation and its own
polynomial predictor. Each pass verifies the contraction, the
fourth-product denominator and, at seven, positive real splitting
on every **closed interval**. The subdivision and Newton proposals
are not themselves assumed correct. For the connection between
the slot system and ordinary products see also the
[physical check](nil_grades_physical.py).

~~~sh
python -B cubic_pairs.py 32 --trap --jobs 3
python -B cubic_pairs.py 44 --trap --jobs 3
~~~

See the [six-product replay](cubic-pairs32-replay.txt) and
[seven-product replay](cubic-pairs44-replay.txt).
