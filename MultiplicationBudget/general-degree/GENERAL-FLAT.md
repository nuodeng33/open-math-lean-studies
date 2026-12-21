# Exact real evaluation with variable starting widths and split shifts

Let $d_{\rm all}(m)$ be the largest $n$ such that every real polynomial
of degree at most $n$ is evaluated exactly by at most m nonscalar products.
Use base-two logarithms except for $\ln$, and write $t=\log m$.
We prove
$$
 \boxed{\displaystyle
 \liminf_{m\to\infty}\left(
     \frac{m^2}{m^2-d_{\rm all}(m)}-t-\log t\right)\ge-4/5 .} \tag{1}
$$
This applies also to the same-degree maximum $d(m)$ of
[MF-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md),
since $d_{\rm all}(m)\le d(m)<m^2$ for large m by
[SECOND-TERM](SECOND-TERM.md). The same lower bound holds for the
denominator remainder with $d(m)$ replaced by the maximum requiring
all products to stay at or below the target degree.
We use [Hernandez's monomial-neighborhood argument](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/hernandez-mf25-2026-12-01/SOLUTION.md)
and the variable chain lengths of [GENERAL-TAPERED](GENERAL-TAPERED.md).
Three features control the constant. A layer can use more products than
all earlier registers combined. Equal-length chains are paired in a single
layer. Finally, a portion of the output shift is placed inside each factor
of a terminal product. The differential still receives the full shift, but
the product of the two variable parts receives a smaller one. This saves a
factor of two in the degree allowance for the longest chains.

## 0. Model

The input registers are $1,X$, all linear combinations over the reals
are free, and a product of two available polynomials costs one gate.
A polynomial already in the linear span can always be used as a register.
We will exhibit a polynomial family with output monic of degree $R$
and a full-rank preimage of $X^R$, with the powers for the fixed
subtraction included in the budget. The degree cap, when imposed, is
$R$ even for the intermediate products. For the statement about every
lower degree at the same budget we keep the cap $R$, without claiming
a cap equal to that lower degree.

## 1. Schedule

For any sufficiently large integer m take $T=\lfloor t\rfloor$ and
$\nu=\lfloor\sqrt T\rfloor$. Put
$$
 r=\left\lfloor\log\frac{mT}{(6/5)(1+8/\nu)}\right\rfloor,\qquad
 D=\frac{mT}{2^{r+1}(1+8/\nu)}\in[3/5,6/5).
$$
Set $k=\lceil 4\log T\rceil,\ q=2^k,\ S=4q^2$, and
$$
 \lambda_0=\max\left\{\frac{16-8D}{84},\ \frac{9-4D}{53}\right\},
 \qquad \lambda=\lceil q\lambda_0\rceil/q .
$$
Thus $21/265\le\lambda\le 2/15+1/q$.
The initial powers and the first three layers will have respective widths
$a(1-b_s)$, where
$$
               (b_0,b_1,b_2,b_3)=\lambda(7,5,3,1).
$$

There are $a$ chains in order $0\le i<a$. Their **labels** j specify their
last level $h=r-j$, and the chains are ordered by nondecreasing label.
The fraction of chains of each label is
$$
 p_j=2^{-j-1}\quad (0\le j<k), \qquad p_k=2^{-k}.
$$
Thus $\bar j=\sum jp_j=1-2^{-k}$.
The fraction of chains with label strictly greater than $j<k$ is
$$
                         \sum_{v>j}p_v=2^{-j-1}.                  \tag{2}
$$
Partition the chains of each label into disjoint pairs. In addition take
$a/2$ products each having two independent free sides (defined below).
There are exactly $a$ terminal products, with $a$ actual chain sides
and $a$ free sides.

Let $M,a$ be given by
$$
 M=\left\lfloor\frac{m-m/(\nu T^2)}
                          {S(r+2-16\lambda-\bar j)}\right\rfloor,
 \qquad a=SM .
$$
Thus $M\asymp m/t^9,\ a\sim m/t$.
The terminal products have $q+1$ groups. Put the free pairs first
in one group. In order of increasing label, split the actual pairs
into groups of $a/(2q)$ products each, keeping each label together.
This gives $qp_j$ groups at label j. All lengths are integral and the
numbers of products per group are multiples of M. Allocate chain
indices in consecutive chunks of M to each side, and pair corresponding
positions in the two chunks. Every group is now a list of chunks of M
products. All start-level cuts are multiples of M as well.

For $0\le s\le3$ put $a_s=a(1-b_s)$. Level 0 supplies powers only.
The active chains at each of levels 1, 2, 3 are the first $a_s$ chains.
All chains are active from level 4 until their designated ends, so
$a_s$ thereafter counts the chains still active. We have $r-k>4$.
Write
$$
       n_s=\sum_{v<s}a_v,\quad e_s=2n_s+a_s,\quad
       U=n_{r+1}=a(r+1-16\lambda-\bar j).
$$
All integer choices use only integer operations or rational floors, since
$r$ can be read from the bit length of the integer part of the ratio defining it.
In particular $U+a\le m-m/(\nu T^2)$ and $U+a=m-o(m/t^2)$.

## 2. Registers, including layers with $a_s>n_s$

Use the initial registers $B_{0,i}=X^i$ for $0\le i<a_0$.
Let $V_s$ be the ordered list of the $n_s$ registers $B_{v,i}$
with $v<s$, first by level then by index. The notation $[V_s]$ always
means a free linear combination with a fresh independent coefficient for
each register. These coefficients and the other free parameters below are
zero at the base point. Fix two nonzero scalars $\delta,\varepsilon$ later.

At level s, divide the indices $0\le i<a_s$ into consecutive strips of
length $n_s$, allowing a shorter last strip. In a strip starting at b
with length w, write $i=b+j$. Define
$$
 l_b=n_s+b,\qquad p_b=\max(n_{s+1},l_b+n_s)=e_s-w,\qquad
 M_{s,i}=V_s[j],\qquad A_{s,i}=X^{l_b}+(\delta\,2^i+\gamma_{s,i})X^{p_b}.          \tag{3}
$$
The list position j is counted from zero. The equality for $p_b$
follows by distinguishing a full strip from the final partial strip.
If a chain starts at s, put $B_{\rm prev}=0$, otherwise
$B_{\rm prev}=B_{s-1,i}$. Each active chain takes one gate
$$
 B_{s,i}=(A_{s,i}+\varepsilon B_{\rm prev}+[V_s])
             (X^{e_s}+M_{s,i}+[V_s])-A_{s,i} X^{e_s}.              \tag{4}
$$
The free coefficient $\gamma_{s,i}$ is initialized at zero. Its two
occurrences, in the input and the subtraction, vary together. The
subtraction uses only fixed powers with free scalar coefficients. The mask $M_{s,i}$ is a
previous register, possibly on a different chain.

For an actual side of index i, starting at $s_0$ and ending at h,
use the following expression and assign it the indicated interval length:
$$
 T_i=\varepsilon^{1+(r+1)i}B_{h,i}+[V_{h+1}],\qquad
             w_i^*=n_{s_0}+\sum_{s=s_0}^h e_s.                    \tag{5}
$$
A free side uses $[V_{r+1}]$ with length $U$.

Within each group, for each position $0\le l<M$ combine the l-th
product of every chunk in that group. List all their sides in a common
order for every l. In that order let the shift of each side be the sum
of the lengths of all preceding sides. The first shift is 0. All lengths
and shifts are independent of l because chunk, birth and strip boundaries
are multiples of M. Let $L_g$ be the total length of the sides at one position in group g.
Write $y_g=X^{L_g},\ P_g=\sum_{g'<g}M L_{g'}$, and $B=\sum_g M L_g$.
Set
$$
 D_*=\left\lceil 2Da\,2^{r-k}/a_0\right\rceil,\qquad R=B+a_0D_*,
 \qquad
 A_g=\min(P_g,\lfloor R/2\rfloor-L_g),\quad Q_g=P_g-A_g.
$$
The bound $L_g<R/2$ for large m follows from §4.
A product of two sides $T',T''$ with shifts $p,p'$ is implemented as
$$
      (X^{A_g+p'}+T')(X^{A_g+p}+T'')-X^{2A_g+p+p'}.                \tag{6}
$$
Call the sum of these expressions at position l in group g $H_{g,l}$.
The subtracted powers will be prepared separately.

The output is
$$
 X^B\left(X^{a_0 D_*}+
      \sum_{u<D_*}(X^{a_0})^u\sum_{i<a_0}\tau_{ui}X^i\right)
   +\sum_g X^{Q_g}\sum_{l<M} y_g^l H_{g,l}-P .                  \tag{7}
$$
The free $\tau_{ui}$ are separate parameters. The fixed polynomial P is the base value of the
middle sum. The top Horner block
uses only the initial width $a_0$.

## 3. The derivative columns

For each free coefficient at (4), including $\gamma_{s,i}$, divide the corresponding column of the
differential of (7) by $\varepsilon^{h-s+1+(r+1)i}$. Take
$\varepsilon\to0$, for now with $\delta\ne0$ fixed. This normalization
keeps only the path along its own chain. Indeed, variation of an earlier
register does not propagate through any $[V_s]$ at the base. The only
other possibility is a mask. If $M_{s,i}=B_{v,i'}$ with $v>0$,
then $i'=j-n_v< i$ by (3). Thus every transfer through a mask increases
the chain index strictly. Its terminal multiplier alone then has exponent
larger than the entire normalizing exponent at the original gate, even
if several changes of chain occur. No negative powers arise elsewhere.
At the first limit the terminal sides vanish, so the derivative
of a side with local shift p gets the multiplier $X^{A_g+p}$ at (6)
and $X^{Q_g+lL_g}$ at (7). Their product is $X^{P_g+p+lL_g}$.
The same statement applies to the columns of the free combinations
in (5) and of free sides, without any initial division.

Write $A_{s,i}$ at $\gamma_{s,i}=0$ for the rest of this section.
At this limit $B_{s,i}^0=A_{s,i}M_{s,i}^0$. In the next limit
$\delta\to0$, induction gives $B_{s,i}^0\to X^{n_s+i}$, since
$M_{s,i}^0\to X^j$. In particular $V_s^0$ becomes the list of
consecutive monomials below $n_s$.

Include in a chain's list of derivative columns the free injection of
$V_{s+1}$ from the first factor of the next gate, or from (5) at the end.
After factoring out the common propagation multiplier, the recursion at
level s gives the columns
$$
       V_{s+1}^0,\qquad A_{s,i}V_s^0,\qquad
                  (X^{e_s}+M_{s,i}^0)\mathcal D_{\rm prev},\qquad
                  X^{p_b}M_{s,i}^0 .       \tag{8}
$$
At birth the previous list is simply $V_{s_0}^0$, supplied by the
first factor there. Thus no free injection is used twice. The final
column comes from $\gamma_{s,i}$. At the base its immediate derivative is
$X^{p_b}(X^{e_s}+M_{s,i})-X^{p_b+e_s}=X^{p_b}M_{s,i}$.
This cancellation keeps the full parameter family in the degree bound
and supplies the otherwise missing column without another product.

Keep every column of the second list. From the first list keep all columns
outside the current strip of new registers. For the new register
$B_{s,k'}^0$ in this strip, $k'\ne i$, use the column operation
$$
       \frac{ B_{s,k'}^0-A_{s,i}M_{s,k'}^0}
                   {\delta(2^{k'}-2^i)}=X^{p_b} M_{s,k'}^0 .
$$
This subtracts one of the retained second-list columns. Omit just the
column of $B_{s,i}^0$. The unchanged first list gives the interval
$[0,n_{s+1})$ except $[l_b,l_b+w)$. The second list fills
$[l_b,l_b+n_s)$. Together they give $[0,p_b)$ without overlap:
either the strip is full or it ends at $n_{s+1}$. The column operation
supplies $[p_b,e_s)$ except $p_b+j$. The final column of (8) supplies
exactly $p_b+j$. Its third list translates all previous leading degrees
by $e_s$, since $j<n_s$. This proves (5)'s full length. A free side
directly gives its entire interval. The top Horner coefficients supply
the remaining $a_0D_*$ positions. The limiting
columns have distinct consecutive leading degrees, so their determinant
is nonzero. First choose $\delta\ne0$ small, then $\varepsilon\ne0$
small, by continuity of the two consecutive limits.

## 4. Degrees and costs

Let $d_s$ bound all chain registers through level s in units of a.
The subtraction in (4) leaves only terms involving a member of $V_s$;
both fixed exponents in $A_{s,i}$ are at most $e_s$. Thus take
$$
     d_0=1-7\lambda,\qquad d_s=d_{s-1}+\max(d_{s-1},e_s/a).
$$
In particular
$$
 d_1=4-26\lambda,\quad d_2=9-53\lambda,\quad
 d_3=\max(18-106\lambda,16-84\lambda)\le8D.
$$
For $s\ge4$, $e_s/a\le2s+1-32\lambda$.
At $s=4$ this is at most $8D$ by
$\lambda\ge(16-8D)/84,\ D\ge3/5$.
For $s\ge5$, use $\lambda\ge21/265$ and $D\ge3/5$ to get
$2s+1-32\lambda\le 2^{s-1}D$, first at 5 and then by doubling.
Hence $d_s\le D\,2^s$ for all $s\ge3$.

Uniformly $n_s=sa+O(a)$, since the mean numbers of skipped start and
end levels are bounded. All actual chains have $h=r-O(\log t)$, so the
assigned width of each is $ar^2(1+O(\log t/t))$. Thus $B\sim m^2$, $D_*=\Theta(m/t^3)$ and
$R-B=\Theta(m^2/t^4)$. In an actual group $M L_g=O(B/q)$;
in the free group $M L_g=aU=O(B/t)$.
In particular $M L_g=o(B/\sqrt t)$ uniformly.

Use $j=0$ for the free group as well. Both sides of a product in group
g have variable parts of degree at most $b'_j=Da2^{r-j}$. We claim
$$
          b'_j\le R/2-\Omega(B/\sqrt t),\qquad
          P_g+M L_g+b'_j\le R.                                    \tag{9}
$$
Indeed $ar^2/(mT)=1+O(\log t/t)$ and $2D2^r/(mT)=1/(1+8/\nu)$.
Together with $B=a^2r^2(1+O(\log t/t))$ this gives the first bound.
For $j<k$, all chains of strictly greater label occur in later groups.
By (2) their total width is
$2^{-j-1}a^2 r^2(1+O(\log t/t))>b'_j$ uniformly for large m.
For $j=k$ use the top block $a_0D_*\ge 2b'_k$. This proves (9).

The uncorrected product in (6) has degree at most $R$ because both
factors have degree at most $\lfloor R/2\rfloor$. Subtract its fixed
power **before** any Horner operation. After multiplication by
$X^{Q_g+lL_g}$ the terms linear in the two variable parts have degree
at most $P_g+M L_g-1+b'_j<R$. The remaining term, their product,
has degree at most $Q_g+M L_g+2b'_j$. For $Q_g=0$ this is strictly
less than $R$ by the margin in (9). If $Q_g>0$, it is
$$
         (P_g+M L_g+b'_j)+(L_g+b'_j-\lfloor R/2\rfloor)<R
$$
by the two halves of (9). All intermediate Horner products also satisfy
the bound because the partial sums use only smaller shifts of the same
corrected products. In (4) the part subtracted from a product has degree
at most $2e_s=O(m)$. Thus even before that subtraction every product
in the chains stays below $R$. The top block in (7) is monic of degree
$R$.

**Fixed powers and subtraction.** Compute powers of $X$ through $a_0$.
Put $z=X^M$. All level and strip endpoints, the local shifts $p,p'$
of (6), and the lengths $L_g$ are multiples of M. The bound
$L_g=O(Sar^2)$ shows that precomputing powers of z through $O(S^2r^2)$
supplies the fixed terms of (4), the local shifts and the group Horner
bases. Use binary powering for each large fixed power in (6) and (7). In (6) the same powers are used throughout a chunk. Only $S$
chunks are needed and no required exponent is above R.

For the fixed base computation, take the chosen nonzero perturbation
scalars, with the free parameters zero. In a chunk $i=i_*+l$ any
mask (3) is another register of some fixed chunk at the **same** position l.
Write $A=X^l,\ C=2^l$. Every register through level 3 is a polynomial
in $z,A,C$, common to its chunk, of degrees $O(S),O(1),O(1)$:
the start powers are $z^{i_*/M}A$, and (4) at the base expands to
$A_{s,i}M_{s,i}+\varepsilon B_{\rm prev}(X^{e_s}+M_{s,i})$.
For $s\ge4$, $n_4/a=4-16\lambda>1$ for large m. All remaining
masks therefore come from levels 0 through 3. The same recursion adds
at most $O(Sr),O(1),O(1)$ to those degree bounds at each level.
In (5) the terminal multiplier takes the form
$\varepsilon^{1+(r+1)i_*}(\varepsilon^{r+1})^l$.
Consequently $H_{g,l}$ at the base has the form
$$
 \sum_{u,v=0}^{O(r)}\sum_{w=0}^2\sum_{b=0}^1
 X^{b A_g} C_{guvwb}(z)(X^u2^v\varepsilon^{(r+1)w})^l .
$$
Here $b=1$ for terms linear in a side and $b=0$ for products of
the two sides. The $C_{guvwb}$ have degree $O(S^2r^2)$, supplied
by the precomputed powers. For each term the sum over l after multiplication
by $y_g^l$ is geometric. It costs $O(t)$ products by binary recursion
for $Z^M,\sum_{l<M}Z^l$ at the relevant base Z. The remaining shift is
either $Q_g$ or $P_g$. This computes P without a second run of the
gates. Scalar preprocessing of the coefficient polynomials costs no gates.
Even before combining terms, the degrees in this calculation are at most
$P_g+ML_g+O(MS^2r^2+Mr)\le B+o(R-B)$. In all binary power computations
use exponents at most the requested one.

**Total cost.** The chain registers including the seed cost at most U
products, and (6) costs a. The remaining cost is
$$
 O\left(D_*+(q+1)M+S^2r^2+(q+1)r^2t+St\right)
                              =o(m/t^{5/2}),
$$
using $M\asymp m/t^9,\ S\asymp t^8$.
This includes the Horner sums and all auxiliary gates, even a separate
binary power $X^{B+a_0 D_*}$ if desired. It fits the reserved budget.

The inverse function theorem now gives the full monic coefficient
neighborhood of the monomial of degree $B+a_0D_*$. For any real
polynomial p of that degree and leading coefficient v, apply it to
$p(sX)/(v s^{B+a_0D_*})$ for sufficiently large s, then undo the
free input and output scalings. For smaller degrees add and subtract
the separately available monomial. Thus $d_{\rm all}(m)\ge B+a_0D_*$.

## 5. Evaluating the constant

In (5) the sum of the starting contributions $n_{s_0}$ equals
$$
 a^2\left((1-b_0)+\sum_{s=1}^3 b_s(1-b_s)\right).
$$
Indeed every chain gets the initial width and fraction $b_s$ of the
chains get the level-s width in their starting contribution. The remaining
sum of assigned chain widths is
$\sum_{s=1}^r a_s(2n_s+a_s)=U^2-a_0^2$.
Since $\sum b_s=16\lambda,\ \sum b_s^2=84\lambda^2$, the total from
actual chains is $U^2+(16\lambda-84\lambda^2)a^2$. Every free side has length U. Thus
$$
 B=U^2+aU+(16\lambda-84\lambda^2)a^2 .
$$
Substitution of $m=U+a+o(m/t^2)$ gives
$$
 \frac{m^2}{m^2-B}
  =\frac{m}{a}+16\lambda-84\lambda^2+o(1)
  =t+\log t-\log D-84\lambda_0^2+o(1).                             \tag{10}
$$
Here $m/a=r+2-16\lambda-\bar j+o(1)$,
$\bar j=1+o(1)$ and $r=t+\log t-1-\log D+o(1)$.

It remains to check $\log D+84\lambda_0^2\le4/5$ on $[3/5,6/5]$.
One can use $0.69<\ln 2<0.7$, for example from the series for
$2\operatorname{arctanh}(1/3)$.

* The function $f(D)=\log D+16(2-D)^2/21$ is concave through $9/10$
  and decreasing from $9/10$ to $6/5$, since on the latter interval
  $D(2-D)\ge24/25$. Its tangent at $3/4$ has slope in $(0,3/100)$
  and value below $-2/5+25/21$ there, by $(3/4)^5<1/4$.
  Thus $f<4/5$.
* The function $\log D+84(9-4D)^2/53^2$ is increasing since
  $D(9-4D)\le81/16$. At $6/5$ its value is below
  $4/15+84(21/265)^2<4/5$, by $(6/5)^{15}<16$.

Their maximum is the required function. Equation (10) proves (1).

## 6. Supplementary checks

Run [general_flat.py](general_flat.py) with Python 3.10+, python-flint
and assertions enabled. The proof above is independent of these checks.
For $T=256,324,400,484,576,784,1024,1600,2304$ the program checks the
schedules at both $m=2^T$ and $m=3\cdot 2^{T-1}$. Without iterating
over the $q$ groups separately, it bounds their widths by label and
checks (9), both shift cases, the integer widths and the sum B. Both
branches in the definition of $\lambda_0$ occur.

Three small examples specify the initial layers and chunks directly.
They split the shifts with nonzero inner and outer parts for actual
pairs, independently of the large-budget degree estimates.
Using $\delta=13,\ \varepsilon=7$ in the field modulo $998244353$,
they propagate all actual first variations, including changes through
masks on other chains. Omitting just the designated own-chain injections
and setting aside the newly varying coefficients, the rows outside
their designated positions give ranks 191, 1512, 1290. Computing all
columns from the products themselves, including the variation in the
subtraction at (4), gives full ranks 202, 1546, 1320. There is no
additional output polynomial supplying the missing positions. In the
second example the first layer has three strips and the next one
includes a partial second strip. The program also checks the base
subtraction by a separate multivariate expansion and geometric sums.
[Run log](flat-replay.txt).
