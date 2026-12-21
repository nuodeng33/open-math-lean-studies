# Exact real evaluation by transferring derivatives between copies

Write $d_{\rm all}(m)$ for the largest degree through which **all**
real polynomials are exactly evaluable with at most m nonscalar
products, starting from $1,X$ and allowing arbitrary real linear
combinations. This includes all lower degrees and the zero polynomial.
Let $P_R$ be the real polynomials of degree at most R, with the
Euclidean coefficient norm. Use $\log=\log_2$, and put $t=\log m$. We prove
$$
 \liminf_{m\to\infty}
 \left(\frac{m^2}{m^2-d_{\rm all}(m)}-t-\log t\right)>-41/100.      \tag{1}
$$
The same bound holds with every intermediate product limited to the
top degree R of the constructed family. It does not assert a cap equal
to each individual lower degree.

The [previous construction](GENERAL-FLAT.md) had the constant $-4/5$.
Here the first six layers share all their derivative information among
several outputs. We use two copies of a short program to certify the
derivatives going **from one copy to another**. This allows source
values and target propagation to be chosen independently for each
determinant test. An additional set of fixed polynomials fills the
diagonal. Eight fixed integer calculations apply to all sufficiently
large m. The number of matrix witnesses requiring numerical certification
does not grow with m. The [full-length construction](SEGMENT-TRANSFER.md)
uses the same eight pairs of determinants to obtain a stronger
remainder bound of $+0.61$.

As in [Hernandez's construction](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/hernandez-mf25-2026-12-01/SOLUTION.md)
we use a regular point and subtract a fixed base polynomial.
The cost of this subtraction is included. In fact a single wiring
gives globally analytic real choices through the stated degree.

## 1. A limit that costs one product

Given two fixed polynomials A and D and two variable linear
combinations F and G, use
$$
       \frac{(A+\varepsilon G)(D+\varepsilon F)-AD}{\varepsilon}
                   =AF+DG+\varepsilon FG.                         \tag{2}
$$
The left side costs one product whenever $A,D,AD$ are available.
We give a budget for the fixed powers needed to supply them.
The right side is a polynomial in the parameters and $\varepsilon$,
including at zero. Only a **nonzero real** $\varepsilon$ will be
used for evaluation. We design a regular point at zero and use the
implicit function theorem to move it to a nonzero value. The bound
on degrees must hold also for the $\varepsilon FG$ term.

## 2. Eight finite linear maps

This section uses a formal variable z. The table gives widths
$(w_0,\ldots,w_4)$ and $w_5=w_6=u$. Put
$$
 N_s=\sum_{i=0}^s w_i,\quad N=N_6,\quad d_0=w_0,\quad
 d_s=\lfloor d_6/2^{6-s}\rfloor\quad(1\le s\le6).
$$
The layer index s counts groups of products, not individual products.
The length L and the individual output lengths $\lambda_j$ are
$$
 L=uN+2\sum_{s=1}^6 N_{s-1}w_s=uN+N^2-\sum_{s=0}^6 w_s^2,
 \qquad \lambda_j=\left\lfloor (L+j)/u\right\rfloor,\quad 0\le j<u.
$$
They sum to L. In every row $d_s\ge2d_{s-1}$, $\lambda_j\le d_6$
and $d_6\ge2N+u$. Write $\delta=d_6/(64u)$.

| First five widths | u | $d_6$ | $\delta$ | L | $\det V$ | $\det J$ |
|---|---:|---:|---:|---:|---:|---:|
| 1,1,2,5,7 | 9 | 136 | $17/72$ | 1220 | 455 | 560 |
| 1,1,2,5,7 | 8 | 136 | $17/64$ | 1072 | 118 | 659 |
| 1,1,2,5,7 | 7 | 136 | $17/56$ | 932 | 813 | 522 |
| 1,2,2,7,8 | 8 | 176 | $11/32$ | 1334 | 735 | 576 |
| 1,2,3,6,8 | 8 | 192 | $3/8$ | 1342 | 609 | 884 |
| 1,1,2,4,5 | 5 | 128 | $2/5$ | 547 | 892 | 888 |
| 1,2,3,6,7 | 7 | 192 | $3/7$ | 1123 | 552 | 390 |
| 2,2,4,8,9 | 9 | 256 | $4/9$ | 1905 | 569 | 366 |

Start a source list with $1,z,\ldots,z^{w_0-1}$. Each of the $w_s$
gates in layer s uses the same list of all $N_{s-1}$ earlier registers.
Append for that gate
$$
                  \sum_{\kappa=1}^2 A_{\kappa}(z)
                                      \sum_i a_{\kappa i}B_i,      \tag{3}
$$
where $B_i$ are earlier registers and the two fixed coefficient
polynomials have degree at most $d_s-d_{s-1}$. All registers through s
have degree below $d_s$.

Independently, in a second copy propagate infinitesimal variations.
The first $w_0$ variations are zero. For each gate append
$$
              \sum_{\kappa=1}^2 D_\kappa(z)
                 \sum_i(b_{\kappa i}\dot B_i+e_{\kappa i} B_i).
                                                                    \tag{4}
$$
Here each e is a fresh free scalar, and D has the same degree allowance
as A. In output j take
$$
                 \sum_i(b_{ji}'\dot B_i+e_{ji}'B_i)
                             \pmod {z^{\lambda_j}},
$$
with i running through the final N registers. This is a square linear
map on the L scalar variations. Its matrix is J. The auxiliary square
matrix V lists the N source registers modulo $z^N$.

Both determinants in the table are nonzero modulo 1009. To reproduce
them, start each row at seed 1234. At every draw replace the seed by
$48271$ times itself modulo $2147483647$ and take its residue modulo
1009. For each gate in order draw its two source sides, then the two
target sides, each time the shift polynomial from constant to highest
allowed degree and then the weights in order. Finally draw the u
target readout rows. Use increasing degrees in each output. The
variation order for the signs is all readouts in order followed by
gates in reverse order, sides and weights in forward order. The two
[reverse](transfer_front.py) and [forward](transfer_front_forward.py)
programs compute the same determinants by different propagation
rules. [Reproduction log](transfer-front-replay.txt). Thus the
determinants are nonzero polynomials over the reals.

## 3. The integer schedule

Take $T=\lfloor t\rfloor,\ \nu=\lfloor\sqrt T\rfloor$,
$k=\lceil4\log T\rceil,\ q=2^k$. Choose the integer r such that
$$
          D=\frac{mT}{2^{r+1}(1+8/\nu)}\in[17/72,17/36).
$$
Use the last row of the table with $\delta\le D$. Set
$$
 \tau=\lceil q\delta/D\rceil/q,\qquad
 p_0=1-\tau/2,\qquad
 p_j=\tau/2^{j+1}\ (0<j<k),\qquad p_k=\tau/2^k.
$$
Thus $0<\tau\le1$, the $p_j$ sum to 1, and
$$
        \sum_{l>j}p_l=\tau/2^{j+1}\ (0\le j<k),\qquad
                        \bar j=\sum jp_j=\tau(1-1/q).
$$
For the chosen row put
$$
 b_s=1-w_s/u,\quad H=\sum_{s=0}^6 b_s,\quad J_0=\sum_{s=0}^6 b_s^2,
 \qquad S=2u q^3,\qquad I=S/u,
$$
$$
 M=\left\lfloor
 \frac{m-m/(\nu T^2)}{S(r+2-H-\bar j)}
 \right\rfloor,\qquad a=SM,\qquad M_0=IM=a/u .
$$
We consider sufficiently large m, so $r-k>7$ and $M>0$.
In particular $a\sim m/t$ and $M\asymp m/t^{13}$.

The first layers have $a_s=w_s M_0$ registers at each level
$0\le s\le6$. There are a chains indexed from 0 to $a-1$.
Assign the first $ap_0$ label zero, the next $ap_1$ label one, and
so forth. A chain of label j runs from 7 through level $h=r-j$.
Let $a_s$ for $s\ge7$ be the number still active at s. Set
$$
 n_s=\sum_{i<s}a_i,\qquad e_s=2n_s+a_s,\qquad
 U=n_{r+1}=a(r+1-H-\bar j).
$$
All widths and boundaries are multiples of M. We have
$U+a\le m-m/(\nu T^2)$ and $U+a=m-o(m/t^2)$.
We use $U$ as a bound on the products for these registers, including
the initial powers. The a additional products are specified in §5.

## 4. Copies, ordinary inputs and variations

Put $Z=X^M,\ z=Z^I$. Index the M copies by $0\le l<M$, and put
$C_l=2^l$. Each group of M consecutive registers with identical roles
and one index per copy is called a chunk. Precompute the initial list
of powers of X below $w_0 M_0$. Equivalently these are
$$
       X^l Z^\beta z^i,\qquad 0\le i<w_0,\quad0\le\beta<I.
$$
The index $\beta$ labels I parallel instances of (3) within each copy.
There is no cost to permute a list of registers.

At each gate each input combination in (2) consists of a fixed linear
combination of earlier registers **from the same copy**, plus a free
combination of all earlier layers, initialized to zero. Use one
independent scalar per earlier register in each free combination.
For the fixed data all coefficients, including those of the shift
polynomials A and D in (2), may be affine functions of $C_l$.
The affine coefficients are constants of the wiring, chosen jointly
below. For fixed l the wiring may be used with ordinary real scalar
weights. At $\varepsilon=0$ and zero free controls every register has
the form
$$
                         X^l B(Z,C_l).
$$

In layers 1 through 6 use (3) in the limit, with the fixed same-copy
combinations restricted to the same $\beta$ and identical for all
$\beta$. In particular at the limit the registers of each such
instance are $X^l Z^\beta$ times its polynomials in z. For the
subsequent levels let $V_s$ be the list of all $n_s$ registers
in the earlier layers. There are u initial output types j of §2,
each with $M_0$ chains in order, one for every $\beta,l$.
In assigning these types to the a chains use the index
$j M_0+\beta M+l$. Here the type j is independent of the termination
label.

On the active chains, use (2) with the two fixed shifts now
polynomials in Z of degree at most $e_s/M$ at layer $s\ge7$.
The fixed combinations can use the whole same-copy part of $V_s$.
The output of a chain ending at h, called its side, is the last
register plus a free combination of $V_{h+1}$. Give the side of
initial type i length
$$
                   w^*=\lambda_i M_0+\sum_{s=7}^h e_s .             \tag{5}
$$
In addition use a free sides, each just a fresh combination of $V_{r+1}$,
of length U. All free controls are zero at the base.

### Variations between different copies

At $\varepsilon=0$ take an ordered pair $l'\ne l$. Vary only the free
weights from registers of copy $l'$ into gates or outputs of copy l.
The direct terms are source register values. Further propagation
uses only the fixed target weights in copy l. All variations are
therefore $X^{l'}$ times polynomials in Z.

For this pair we claim full rank on the coefficients of Z below
$w^*/M$ on each actual side and $U/M$ on each free side of copy l,
after suppressing $X^{l'}$. The rows are considered separately on
each side for now. The affine dependence on C allows arbitrary
independent assignments for these two copies, since $C_l\ne C_{l'}$.

Choose the two sets of data in §2. Through layer 6 and the injection
into the first input at layer 7, they give precisely the L variations
per ordered pair of indices $\beta',\beta$. In detail, take the
first combination at layer 7 to have fixed part equal to the
specified target readout of §2 within the same $\beta$. Its free
weights are the readout variations there, one for every earlier
source register. For each $\beta',\beta$ the source factor is
$Z^{\beta'}$, so the L-row assertion with variable z holds on that
residue class. Interlacing $\beta'=0,\ldots,I-1$ fills, for each
$\beta$ and each initial output i, all positions below $\lambda_i I$.
No variation is used twice. In the source copy the earlier list
projects onto all powers below $n_7/M=NI$ by the V determinant.

For each subsequent layer maintain this last source property with
$n_{s+1}/M$ in place of $n_s/M$. Indeed take one shift $Z^{n_s/M}$
and the other zero in the source copy. Choose linear combinations
giving the first $a_s/M$ monomials modulo $Z^{n_s/M}$ before that
shift. This is possible since $a_s\le n_s$. The resulting columns
together with the earlier list fill the required larger quotient.

In the target copy, for every $s\ge7$ use shifts
$$
                         Z^{e_s/M},\qquad Z^{n_{s+1}/M}
$$
on the first and second combinations, respectively. The first fixed
combination is the readout just described at 7 and the immediately
preceding chain register at later levels. The second fixed combination
is zero. Count the free injection from $V_{s+1}$ into the **next**
first input, or into the side if this chain ends, at this step.
Then the derivative list consists of

* that injection, filling the first $n_{s+1}/M$ positions,
* the second input variation from $V_s$, shifted by $n_{s+1}/M$,
  filling the next $n_s/M$,
* the preceding variation, shifted by $e_s/M$.

This is triangular in increasing order of power. Terms above a
listed interval can be removed using the later intervals.
The last part is jointly onto on its previous intervals, including
when the first six layers couple different chains. Induction gives
(5) divided by M. A free side uses just the source list through
level r and so has the asserted rank as well.

For clarity, the total number of rows and of variables per ordered
pair, using B from (6) below, is
$$
     I^2 L+\sum_{s=7}^r (a_s/M)(e_s/M)+(a/M)(U/M)=B/M^2 .
$$
The term at 7 in the sum counts the second input there and the next
injection. The first input at 7 is already counted in $I^2 L$.

Thus for each ordered pair the determinant is a nonzero polynomial
in the affine coefficients of the fixed data. The product over
the finitely many pairs is nonzero. Fix a single real assignment
making all of them nonzero. This argument does not require the same
special choices of source and target to work literally at every pair.

### The missing diagonal

Write $w_{\max}$ for the maximum of all side lengths, including U.
Prepare
$$
                 Q_j=Z^j\sum_{l=0}^{M-1}X^l,
                       \qquad 0\le j<w_{\max}/M .
$$
The sum is already available from the initial powers. Give **each**
side independent free coefficients on this list up to its assigned
length divided by M. In copy l the coefficients of residue l are
now all free in its indicated interval. Changes at other residues
are removable by the off-diagonal variations just proved, since
each of those variations affects only that residue and that copy.
This proves joint surjectivity onto the separate intervals of
**all** sides. Relying on the two-copy determinants on the diagonal
would not be justified.

## 5. Assembling the intervals

There are $2a$ sides. Put all free sides in the first group. In order
of increasing termination label, partition the actual sides into $q^2$
groups each of $a/q^2$ sides, keeping a single label within each group.
Indeed each $p_j q^2$ is integral. Pair the chunks of each group
arbitrarily, matching equal copy positions l. The chunk counts
$S, S/q^2$ are even. Thus a products suffice.

Within group g use a common order of the side chunks. The local
shift p assigned to a chunk is the sum of the preceding side lengths
at one copy position. Use $L_g$ for their total at that position and
$$
 P_g=\sum_{g'<g}M L_{g'},\qquad B=\sum_g M L_g .
$$
Thus the interval of a side of length w starts at
$b=P_g+l L_g+p$ and has length w. All starts and lengths are
multiples of M and the intervals partition $[0,B)$.
To see the total length, the contributions at layer 7 before
the first shift sum to $M_0^2 L$ and all later additions in (5)
sum to $U^2-n_7^2$ by telescoping. Hence
$$
            B=U^2+aU+(H-J_0)a^2 .                                \tag{6}
$$

Set $a_0=w_0 M_0$ and put
$$
       D_*=\left\lceil 2\delta a2^{r-k}/a_0\right\rceil,\qquad
       R=B+a_0 D_* .
$$
Use the split shifts of [GENERAL-FLAT](GENERAL-FLAT.md) with
$$
       A_g=\min(P_g,\lfloor R/2\rfloor-L_g),\qquad Q_g=P_g-A_g.
$$
For fixed $0<\eta<1$, multiply each side by the scalar
$\eta^{B-b}$. For two such scaled sides $T',T''$ with respective
local shifts $p,p'$ use one product
$$
 \frac{(X^{A_g+p'}+\varepsilon T')
       (X^{A_g+p}+\varepsilon T'')-X^{2A_g+p+p'}}{\varepsilon}.
                                                                    \tag{7}
$$
Let $H_{g,l}$ be the sum of the corrected products at position l
in group g. The output is
$$
 X^B\left(X^{a_0D_*}
    +\sum_{j<D_*}X^{a_0 j}\sum_{i<a_0}c_{ji}X^i\right)
       +\sum_g X^{Q_g}\sum_{l<M}X^{l L_g}H_{g,l}-P.                 \tag{8}
$$
All c are fresh parameters initialized to zero. Here P is the value
of the group sum at $\varepsilon=0$ and at the zero free controls,
with all fixed choices including $\eta$ kept. It will be computed
once as a fixed polynomial. The initial output at the limit is $X^R$.

The differential at $\varepsilon=0$ in the group sum is exactly
the sum of the side differentials shifted by $X^b$ and scaled
by $\eta^{B-b}$. Restrict to the first B coefficient rows.
For each interval starting at b divide its rows by $\eta^{B-b}$.
No later interval can contribute. The spill from a side with start
$b'<b$ carries the factor $\eta^{b-b'}$, tending to zero as
$\eta\downarrow0$. Thus the limiting matrix is precisely the matrix
of **separate truncated intervals** proved onto in §4. This step is
needed because the initial six layers can couple several outputs.
Fix a small nonzero $\eta$ for full rank. The remaining $a_0D_*$
positions are filled by the c variables, which do not affect earlier
positions.

## 6. Degrees, subtraction and cost

Use a strict degree bound $d_s M_0$ on all registers through layer s
for $0\le s\le6$. This follows from the shift allowance in §2 and
$d_s\ge2d_{s-1}$, including the last term of (2). For $s\ge7$ the
strict bound is $\delta a 2^s$. In fact $e_7=2n_7+a\le d_6M_0$
and $e_{s+1}-e_s=a_s+a_{s+1}\le 2a$, so $e_s\le\delta a2^{s-1}$.
This also bounds the degrees of the two shifts in (2) at these
levels. The unsubtracted products in (2) stay within the ultimate
degree cap since all fixed shifts have degree $O(m)$ and the
largest bound on the variable terms is at most $R/2$ as shown below.

For all s we have $n_s=sa+O(a)$ since both the initial width losses
and the mean termination label are bounded. We have
$r=t+\log t+O(1)$, $k=O(\log t)$ and $a=m/(t+O(\log t))$.
Every actual side has length
$a r^2(1+O((\log t)/t))$. Thus $w_{\max}/M=O(S t^2)$, $B\sim m^2$
and $D_*=\Theta(m/t^3)$, so $R-B=\Theta(m^2/t^4)$. The polynomials used for the diagonal
have degree at most $w_{\max}=O(mt)=o(R-B)$. In an actual group
$M L_g=O(B/q^2)$ and in the free group $M L_g=aU=O(B/t)$.

For a group of label j use $b'_j=\delta a2^{r-j}$ as the degree
allowance for each variable side, with $j=0$ in the free group.
The diagonal polynomials also fit, since $b'_k=\Theta(m^2/t^4)$.
Uniformly,
$$
        b'_j\le R/2-\Omega(B/\sqrt t),\qquad
                       P_g+M L_g+b'_j\le R .                      \tag{9}
$$
For the first inequality use
$$
         2b'_0=\frac{\delta}{D}\frac{amT}{1+8/\nu}
                \le\frac{B(1+O((\log t)/t))}{1+8/\nu}.
$$
For the second, when $j<k$ the total length of all groups with
strictly larger label is
$$
       \frac{\tau}{2^{j+1}}a^2 r^2(1+O((\log t)/t))>b'_j ,
$$
using $\tau\ge\delta/D$ and the same margin. These groups occur
later, also for the free group. For the last label the top block
has length at least $2 b'_k$.

Thus $A_g\ge0$ and the unsubtracted product in (7) has both factors
of degree at most $\lfloor R/2\rfloor$. After subtraction and the
shifts in (8), the linear terms have degree below
$P_g+M L_g+b'_j$. The term quadratic in the sides has degree at
most $Q_g+M L_g+2 b'_j$. If $Q_g=0$, this is below R by the first
part of (9) and the group size bound. Otherwise it equals
$$
             (P_g+M L_g+b'_j)+(L_g+b'_j-\lfloor R/2\rfloor)<R.
$$
The group Horner sums use only smaller shifts of already corrected
terms. The first term in (8) is monic of degree R. Thus the whole
family is monic of degree R, with the same cap for all products.

### Auxiliary computations

The initial powers supply Z, or it may be computed separately by
binary powering. The two shifts in (2) and their product are
polynomials in Z of degree polynomial in t. All local shifts and
$L_g$ are multiples of M with polynomial-size quotients in t.
Precompute powers of Z through the required polynomial bound.
The additional diagonal list costs at most $O(S t^2)$ products.
The large fixed powers of X in (7) depend only on paired chunks,
not on l. These and all large shifts of groups and the top block
can be supplied by a polynomial number in t of binary powering
steps. The top block uses $O(D_*)$ products by Horner evaluation
in $X^{a_0}$ with free coefficients on the initial powers.

Here is why computing P does not require repeating the circuit.
At the base and $\varepsilon=0$ every same-copy combination only
uses registers $X^l B(Z,C_l)$ of that copy. The recurrence (2)
is then linear in the earlier registers, with polynomial coefficients
of degree $O(S)$ in Z for each early layer and $O(St)$ for each
later layer. It increases the degree in $C_l$ by at most two per
layer. Consequently the polynomials B for the base values have
degrees $O(St^2)$ in Z and $O(t)$ in C. This remains true uniformly
in the chunk index. For each side chunk in group g with local
shift p, the base term in the sum in (8) is of the form
$$
   \eta^{B-P_g-p}X^{P_g+p}
      \sum_{j=0}^{O(t)} B_j(Z)
       \sum_{l=0}^{M-1}(X^{L_g+1}2^j\eta^{-L_g})^l .              \tag{10}
$$
The $B_j$ are fixed polynomials available by linear combinations.
The free sides give zero. Compute each geometric sum in $O(\log M)$
products by doubling the length together with the required power.
There are only $O(S)$ chunks, with polynomially many terms per chunk.
Even before collecting like terms, all degrees in (10) are at most
$B+O(M S t^2+M)=B+o(R-B)$. All needed scalar factors are real and
free in this model. This calculation uses the base **at the limit**,
not the base at the later nonzero perturbation.

The total overhead, including Horner combinations of the groups and a
separate monomial $X^R$ for subtraction, is
$$
            O(D_*+(q^2+1)M+\operatorname{poly}(t))
                        =o(m/t^{5/2}).
$$
It fits the reserved $m/(\nu T^2)$. The fixed powers use exponents
no larger than the required ones. Since the algebraically expanded
form of (8) extends polynomially to $\varepsilon=0$, the full-rank
minor there yields, for sufficiently small fixed nonzero $\varepsilon$,
a regular preimage of $X^R$ by the implicit function theorem. This uses
only the original products at nonzero $\varepsilon$. All powers
prepared solely for fixed terms are kept separate from the lists of
variable registers.

The local inverse in R independent controls can be chosen real
analytic. Given any $p\in P_R$, take
$X^R+p_</u(p)$ where $p_<$ removes the coefficient of degree R
and $u(p)=C(1+\|p\|^2)$ with a sufficiently large constant C.
This monic target lies in the inverse neighborhood. Subtract $X^R$,
multiply by $u(p)$ and add back $p_R X^R$. Thus all degrees through R
are covered by a single analytic choice of real weights.

## 7. The explicit constant

Since $m=U+a+o(m/t^2)$, equation (6) gives
$$
 \frac{m^2}{m^2-B}=\frac m a+H-J_0+o(1)
            =t+\log t-\big(\log D+\delta/D-1+J_0\big)+o(1).
$$
Indeed $m/a=r+2-H-\bar j+o(1)$,
$r=t+\log t-1-\log D+o(1)$ and $\bar j=\delta/D+o(1)$.
The expression in parentheses is increasing on each table interval,
since $D\ge\delta$ and $\ln2<1$. At its right endpoint $E$ it
is strictly below $41/100$ in all eight rows. For an integer check, write $41/100-\delta/E+1-J_0=A/B'$ in lowest
terms with positive denominator, and compare $E^{B'}$ with $2^A$.
The last right endpoint is $17/36$. Since the table is finite the
strict margins have a positive minimum. Passing to $R\ge B$ gives
(1). The [reverse checker](transfer_front.py) also verifies these
eight integer inequalities. Its additional 112 schedules only check
the indexing and estimates and are not used to infer their eventual
validity.
