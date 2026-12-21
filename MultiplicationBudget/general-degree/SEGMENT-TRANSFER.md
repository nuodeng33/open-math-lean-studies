# Exact real evaluation with all chains at full length

The template table, $V,J$ determinants, and the one-product operation
are those of [TRANSFER-FRONT §§1–2](TRANSFER-FRONT.md). Use $\mathcal J$ for the determinant
matrix, reserving $J$ below for an integer. All logs have base two
unless written $\ln$. For all sufficiently large budgets the argument
below gives a fixed real wiring of at most $m$ products, with an analytic
choice of real weights on $P_R$, all intermediate product degrees
at most $R$, and
$$
 \liminf\left(\frac{m^2}{m^2-R}-\log m-\log\log m\right)>0.61.
$$
Here $P_R$ denotes real polynomials of degree at most R, with the
Euclidean coefficient norm. The model is
[MF-25](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md).
Every limit estimate below is uniform over the eight rows.

We assign **separate** output intervals to the contributions of the
last few levels of a chain. A monomial in one factor of each product
moves the old derivatives to the next interval. Thus all chains can
use all levels. We pay for every fixed power and every unoccupied
interval. Varying the width of the first six layers handles rounding
of the number of levels.

The finite input consists of eight nonvanishing determinant pairs,
independently computed in both directions [here](transfer-front-replay.txt).
The [integer checks](segment_transfer.py) verify the inequalities at
the endpoints. The finite scheduling examples in the [log](segment-replay.txt)
are supplementary.

## Widths and the upper neighbor

Put $t=\log m$, $T=\lfloor t\rfloor$, $\nu=\lfloor\sqrt T\rfloor$,
$k=\lceil 4\log T\rceil$, $q=2^k$, $G=q^3$.
Choose the unique integer $r$ such that
$$
 D=\frac{mT}{2^{r+1}(1+8/\nu)}\in(2/9,4/9].
$$
Use the first row with $d_6/(64u)\ge D$. Write $L_*$ for the length
in the template table, and $N=\sum_{i=0}^6w_i$ with $w_5=w_6=u$.
Set
$$
 S=2q^6,\quad J=\lfloor S\,64D/d_6\rfloor,\quad
 h_i=1-w_iJ/S,\quad H_0=\sum h_i,\quad H_2=\sum h_i^2,
$$
$$
 M=\left\lfloor\frac{m-m/(\nu T^2)}{S(r+2-H_0)}\right\rfloor,
 \qquad M_0=JM,\quad a=SM.
$$
Levels $0\le i\le6$ have $a_i=w_i M_0$ members. Every subsequent
level through $r$ has $a$ members. Write
$n_s=\sum_{i<s}a_i$, $e_s=2n_s+a$ for $s\ge7$, so
$U=n_{r+1}=a(r+1-H_0)$, $U+a\le m-m/(\nu T^2)$,
$U+a=m-o(m/t^2)$. In particular $a=m/(t+O(\log t))$.
The eight left endpoints $D_-$ of the intervals satisfy
$$
 (64D_-/d_6)N>3,\qquad (64D_-/d_6)(d_6-2N)>6.
$$
Thus the floor leaves $a\le n_7$, $e_7\le d_6M_0\le64Da$.
For $s\ge6$ use $b_s=d_6 M_0 2^{s-6}$ as a strict degree bound on corrected
registers. Since $e_{s+1}-e_s=2a$ and $e_7\le b_6$, we have
$e_s\le b_{s-1}$ through $r$. Write $s_0=r-k$ and $\beta=b_{s_0}$.

## The long pieces

For two fixed polynomials A and D and two combinations F and G of
previous registers the operation used throughout is
$$
   AF+DG+\varepsilon FG
      =\frac{(A+\varepsilon G)(D+\varepsilon F)-AD}{\varepsilon}.
$$
It costs one product with $A,D,AD$ supplied. We implement it for
nonzero $\varepsilon$. At zero we use the polynomial extension
on the left. Each input has its own free coefficients on the
specified preceding list, initialized to zero. The letters in this
identity are local to it.

Group copies $0\le l<M$ by like roles, one register per $l$ per
chunk, and take $C_l=2^l$, $Z=X^M$, $z=Z^J$. For the first six layers use $J$ parallel instances within each
copy, as in [the earlier construction §4](TRANSFER-FRONT.md).
Take the initial powers $X^lZ^j z^i$ for $0\le j<J,\ 0\le i<w_0$,
including 1. They are all powers through $a_0-1$. At layer s the
two shifts are polynomials in z of degree at most $d_s-d_{s-1}$,
where $d_0=w_0$ and $d_s=\lfloor d_6/2^{6-s}\rfloor$ for
$1\le s\le6$. Fixed inputs use the same instance of the same copy
and are shared across instances. Free weights use the full earlier
list $V_s$, of length $n_s$. Fixed weights and the coefficients of
the shifts vary affinely with $C_l$. This allows independent choices
at any two distinct copy positions and gives the two-copy derivative
of the table. The strict degree bound $d_s M_0$ follows by induction,
using $d_s\ge2d_{s-1}$.
The $uM_0$ template chains have initial lengths $\lambda_i M_0$,
with $\lambda_i=\lfloor(L_*+i)/u\rfloor$ for $0\le i<u$.
The index l varies fastest. Each chunk has one chain per copy.
There are $a-uM_0$ more chains, each of initial length $n_7$.
Each uses an independent free input on $V_7$ for the first combination
at level 7. Its *fixed* part is zero in the special target assignment.
As usual this fixed part may vary affinely with $C_l$ and may be
nonzero in the source assignment. This preserves the source-rank
step at 7, including these additional chains.

Through $s_0$ use [TRANSFER-FRONT §4](TRANSFER-FRONT.md) with all
chains active. For $7\le s\le s_0$ the two fixed shifts are
polynomials in Z through degree $e_s/M$. The fixed combinations
can use all earlier registers in the same copy with the same
affine dependence on $C_l$. At the
limit of the one-product rule each input variation uses the base
values of its free source registers. For a pair $l'\ne l$ fix the
target template readouts in copy $l$, zero fixed extra readouts,
and the independent source template in copy $l'$. The new readout
variations into each extra chain fill $n_7/M$ positions by the
source determinant. In subsequent steps the source list through
level $s$ fills $n_{s+1}/M$ low powers of $Z$, by adjoining
$a/M$ new leading positions starting at $n_s/M$. The target list
uses first and second shifts $X^{e_s},X^{n_{s+1}}$ and has a free
injection on $V_{s+1}$ at the next first input. This places three
blocks of lengths $n_{s+1},n_s$ and the previous length, divided
by $M$ within each ordered pair. The triangular argument works
jointly on all chains. It gives long pieces of lengths
$$
 W_c=W_c^{\rm init}+\sum_{s=7}^{s_0}e_s
$$
for the $S$ chunks $0\le c<S$, including the injection on
$V_{s_0+1}$ in the first input at the next level.

Each of the last $k$ levels will give a separate piece of length
$e_s$ in every chain. Let $W_{\max}=\max_c(W_c+\sum_{s>s_0} e_s)$.
Then all $W_c\asymp W_{\max}\asymp mt$ and $e_s=O(m)$.
The initial lengths summed over all copies are
$$
 M_0^2L_*+(a-uM_0)n_7=an_7+n_7^2-M_0^2\sum_iw_i^2.
$$
The later lengths sum to $U^2-n_7^2$. Thus the total actual length
$B'$ and the free length $F$ satisfy
$$
 B'=U^2+(H_0-H_2)a^2,\qquad F=aU,\qquad B=B'+F.
$$
Here $B'\sim m^2$, $2b_r\le amT/(1+8/\nu)$ and $b_r\sim m^2/2$, so
$b_r<B'/2-\Omega(B'/\sqrt t)$ and $\beta=b_r/q=\Theta(B'/t^4)$.

## Placement

Use $G$ rows of $M$ cells of length
$$
 L=M\left\lceil\frac{B'/(GM)+W_{\max}}M\right\rceil,\qquad
 H=ML,\qquad R=F+GH+a_0\left\lceil4\beta/a_0\right\rceil.
$$
The free group occupies $[0,F)$ before the rows. We have
$$
 0\le GH-B'\le GM(W_{\max}+M)=O(B' G/S)=O(B'/q^3).
$$
In particular $H=\Theta(B'/q^3)$,
$H=o(\beta/q)$, and $L=\Theta((S/G)mt)$. A chunk
with long piece in row $0\le y<G$ places its pieces in rows
$$
 y_s=\left\lfloor\alpha_s y\right\rfloor,\qquad
 \alpha_s=1-(1-1/q)(b_s-\beta)/B',\qquad s_0\le s\le r.
$$
These numbers are independent of $l$ and $y_{s_0}=y$.
They are nonincreasing in $s$ with $\alpha_s>1/2$.

Process rows in descending order. Each row first receives the
pieces committed by larger rows. For a given $s>s_0$, any destination
has at most two source rows, each with at most $L/\min W_c$ chunks.
Thus the total incoming short length per cell is $O(Lk/t)=o(L)$.
Take the next available chunk as long as its long piece and all
of its short pieces due in this same row fit in the cell. Commit
the other pieces to smaller rows. If any chunk were left at the
end, every row would have received length strictly above
$L-W_{\max}$ per cell, exceeding $B'/M$ in total over the rows.
This proves completion, even if the first unused chunk changes
width between rows.

In each row order pieces by decreasing $s$ with the long pieces
last and any fixed order at a tie. Pack against the left endpoint,
with one possibly empty gap at the right of each cell.
Let $p_{s,c}$ denote the local start and put
$$
 z_{s,c,l}=F+Hy_s+lL+p_{s,c},\qquad
 \gamma_{s,c}=z_{s-1,c,l}-z_{s,c,l}\quad(s>s_0).
$$
All starts, lengths and jumps are multiples of $M$. The jumps
are independent of $l$. In a single row the order gives
$\gamma_{s,c}\ge e_s$. Across rows the difference is at least
$H-L+e_s\ge e_s$ since $p_{s,c}\le L-e_s$. In either case,
$$
 \gamma_{s,c}
 =(1-1/q)b_{s-1}\frac{y}{G}\frac{GH}{B'}+O(H+L)
 \le b_{s-1}.
$$
Indeed $GH/B'=1+O(q^{-3})$, whereas
$H=o(\beta/q)$ and $b_{s-1}\ge\beta$. This accounts for
both row rounding and all local offsets.

## Realizing the jumps in one product per level

At each short step $s>s_0$, abbreviate the previous corrected
register by $Y_{s-1}$. Use the one-product rule with
$$
 A_s=X^{\gamma_{s,c}},\qquad
 D_s=\theta_l X^{n_s+cM}+(1-\theta_l)X^{n_{s+1}},
 \qquad \theta_l=\theta(C_l),
$$
where $\theta$ is an affine polynomial. Set
$$
 Y_s=A_s(Y_{s-1}+f_{s-1})+D_s(X^l+g_s)
       +\varepsilon(Y_{s-1}+f_{s-1})(X^l+g_s).
$$
Here $f_i$ is a free combination of $V_{i+1}$ and $g_s$ of $V_s$,
all zero at the base. We also allow independent diagonal corrections
in $f_i$, described below. The final side is $Y_r+f_r$. This uses
the *initial power* $X^l$ in the second fixed input. In particular,
there is no derivative through that input. The additional fixed
polynomials $A_s,D_s,A_sD_s$ use polynomially many distinct monomials
in $t$ because $c$ has only $S$ values and the exponents do not
depend on $l$. All are available by binary powering.

At the limit and the base, choose $\theta_{l'}=1,\theta_l=0$
for a pair of different copies. In the source, $A_s$ does not
contribute below $n_{s+1}$, and the other term is exactly
$X^{l'+n_s+cM}$. This fills the new $a/M=S$ source positions.
In the target, the short piece at step $s$ has differential
$$
                           \dot f_s+D_s\dot g_s .
$$
It fills all $e_s/M$ low $Z$ positions after removing $X^{l'}$.
Indeed the first term covers $n_{s+1}/M$, and the second is
shifted by this amount and covers the next $n_s/M$. At every
assignment, earlier differentials propagate only by $A_s$.
More explicitly $\dot Y_r+\dot f_r$ is the sum of the long
differential $\dot Y_{s_0}+\dot f_{s_0}$ and the short differentials
above, each shifted by $X^{z_{s,c,l}-z_{r,c,l}}$.

A free side is a fresh combination of $V_{r+1}$ of length $U$.
For each ordered pair all the low coefficient projections of these
separate pieces are jointly onto at the indicated assignment.
The initial part has $J^2L_*+(S-uJ)NJ$ independent rows per
ordered pair. Each later step adds $(a/M)(e_s/M)$ rows and
the free sides add $(a/M)(U/M)$. The sum is $B/M^2$. Each free
injection is counted once. These are maps to individual pieces
before applying the final shifts.
The product of the finitely many corresponding determinant polynomials
is nonzero, allowing a common real choice of the fixed data for all
pairs. The fixed coefficients in earlier layers, including the
non-template chains, are affine in $C_l$ as in TRANSFER-FRONT.
For a piece of length $w$, add the free diagonal corrections
$$
 \sum_{0\le j<w/M} d_j Z^j \sum_{l'=0}^{M-1}X^{l'}
$$
to its $f_i$, or directly to a free side, with separate coefficients.
This makes its own residue freely controllable. The other residues
can be canceled using the independent off-diagonal maps. The whole
diagonal list costs $O(W_{\max}/M)=O(St^2)$ products and fits below
$\beta$. All corrected $Y_s$ satisfy the strict cap $b_s$ because
$e_s\le\gamma_{s,c}\le b_{s-1}$ and $n_{s+1}\le e_s$. The raw
products before subtraction are also of degree at most $b_s$ in
the short levels. The earlier raw products have fixed terms of
degree $O(m)$ and variable terms below $b_{s_0}$.

## Final products and weighting

Group the actual chains by row $y_r$ of their last short piece.
For such a row use $P=F+Hy_r$ and cell length $L$. The free sides
have $P=0$ and cell length $L_f=F/M$, with successive local offsets
$0,U,\ldots,(S-1)U$. Write $L_g$ for the relevant cell length and
$H_g=ML_g$. Every group has $H_g=o(B'/\sqrt t)$. For an actual row
$$
 P+H+b_r-(F+GH)
 \le b_r-(1-1/q)(b_r-\beta)GH/B'+H
 \le \beta+(b_r-\beta)/q+H\le(2+o(1))\beta .
$$
This uses $q<2T^4$. Consequently $P+H_g+b_r<R$ in every group,
including the free group. Also $2b_r+H_g<R$.

For an actual side at index $l$ assign the multiplier
$\eta^{R-z_{s_0,c,l}}$, with $0<\eta<1$. For a free side use its
own start in the exponent. Pair chunks within each group, with
equal copy positions. For an odd last chunk in a row use a zero
partner. The cost is at most $a+O(GM)$ products. Use
$$
 A=\min(P,\lfloor R/2\rfloor-L_g),\qquad Q=P-A .
$$
For two scaled sides $T',T''$ with offsets $p,p'$ in that group
(the actual offsets are $p_{r,c}$), take
$$
 \frac{(X^{A+p'}+\varepsilon T')(X^{A+p}+\varepsilon T'')
                       -X^{2A+p+p'}}{\varepsilon}.
$$
A zero partner can have offset zero. Within a group sum at each $l$,
use Horner in $X^{L_g}$ in descending $l$, and multiply by $X^Q$.
At the limit this places each side at its assigned last start,
so the jumps put the differentials exactly at all earlier assigned
starts. Each raw product has degree at most $R$. After the shifts
the linear terms have degree below $P+H_g+b_r$. The quadratic
term has degree at most $Q+H_g+2b_r$. If $Q=0$ this is below $R$.
Otherwise it equals
$$
       (P+H_g+b_r)+(L_g+b_r-\lfloor R/2\rfloor)<R.
$$
Every partial Horner calculation uses smaller shifts of already
corrected terms, so also respects the cap.

Each short differential has an exclusive set of columns, since
the fixed second input has zero differential. In the rank argument
alone, multiply these columns by
$\eta^{z_{s_0,c,l}-z_{s,c,l}}$, including their diagonal columns.
Thus every piece has the common law $\eta^{R-z}$ for start $z$.
Scaling all the physical sides by their long start is sufficient.
In the occupied rows, divide each coefficient row belonging to the
piece at $z$ by $\eta^{R-z}$. Later pieces cannot contribute.
Spill from any earlier piece at $z'<z$ has factor $\eta^{z-z'}$.
The limit as $\eta$ decreases to zero is the onto map of separate
truncated intervals, including the coupled long pieces. A small
fixed positive $\eta$ therefore gives rank on the occupied rows.
Independent direct coefficient columns on all cell gaps and the
top interval $[F+GH,R)$ complete the rank to $R$.

## Subtraction, cost and asymptotics

Subtract the base group sum evaluated at zero controls and at
$\varepsilon=0$, with the chosen $\eta$ kept fixed. For a long
piece the base value before placement is $X^l B_c(Z,C_l)$ as in
TRANSFER-FRONT §6, with respective degrees $O(St^2)$ and $O(t)$.
For a short piece the corresponding polynomial is just $D_s X^l$.
The shifts in every term before summing over $l$ have the form
$z_{s,c,0}+lL$. The scalar on the entire chain is
$\eta^{R-z_{s_0,c,0}-lL}$. Thus for each coefficient of $C_l^j$
the sum uses
$$
 \eta^{R-z_{s_0,c,0}} X^{z_{s,c,0}}\,
 B_{s,c,j}(Z)\sum_{l=0}^{M-1}(2^j\eta^{-L}X^{L+1})^l .
$$
There are polynomially many terms in $t$. Each geometric sum costs
$O(\log M)$ multiplications. Each term has degree at most
$F+GH+O(mt+M)=F+GH+o(\beta)$, including the intermediate
powers needed for the sums if computed up to length $M$.
The free sides have zero base.

The cell gaps have total length $GH-B'$ and there are at most
$GM$ of them. For each gap use Horner in $X^{a_0}$ with free
linear combinations of the initial $a_0$ powers, truncating the
final block to its available width, and shift by the gap start.
Each shift costs $O(t)$ using binary powering. The overhead is
$$
 O((GH-B')/a_0+GMt)=O(mt/q^3).
$$
The top block costs $O(\beta/a_0+t)=O(m/t^3)$ and includes
a fixed monomial $X^R$. Keep a separate copy of the monomial
available for the final rescaling. All gap and top controls are
zero at the base. The grouped Horner sums use $O((G+1)M)$ products.
All remaining fixed terms, including the subtraction above and the
powers needed by the paired products, cost $\operatorname{poly}(t)$.
The total overhead beyond $U+a$ is $o(m/t^{5/2})$, within the
reserved budget.

After subtraction and adding the top block, the output is monic
of degree $R$ and equals $X^R$ at the limit and zero controls.
The output extends polynomially in $\varepsilon$ by expanding
the corrected one-product formulas. The rank just proved supplies
a regular preimage of $X^R$ for some fixed nonzero real
$\varepsilon$ by the implicit function theorem. At this value all
gates use the actual one-product formulas. The analytic local
inverse, applied to the monic target
$X^R+p_{<R}/(C(1+\|p\|^2))$ with $C$ large, gives a global analytic
choice after the free linear rescaling with the separate $X^R$.

Finally $m=U+a+o(m/t^2)$, so
$$
 \frac{m^2}{m^2-B}
 =\frac m a+H_0-H_2+o(1)
 =t+\log t+1-\log D-\sum_{i=0}^6(1-64w_iD/d_6)^2+o(1).
$$
This uses $J/S=64D/d_6+O(1/S)$ and $r=t+\log t-1-\log D+o(1)$.
Write $h(D)$ for the constant term. In all eight intervals
$2\sum_i(64w_iD_-/d_6)^2>5>1/\ln2$, whence $h''(D)<0$.
Both endpoints $z$ of each interval satisfy $h(z)>.61$.
An exact check writes
$.39-\sum_i(1-64w_i z/d_6)^2=A/B_0$ with $B_0>0$ and compares
$z^{B_0}$ with $2^A$. Equivalently one can round $A/B_0$ down
to a multiple of $10^{-4}$ before exponentiating. This stronger
check is made in [segment_transfer.py](segment_transfer.py).
There are only sixteen comparisons.
The strict uniform margin passes to $R\ge B$, with
$R-B=O(m^2/t^4)$, completing the estimate.
