# Two rectangles for the positive last coefficient at degree 32

Use [SQUARE-ZERO-32 §1](SQUARE-ZERO-32.md) with zero second layer,
and the same six labels. Fix any limiting data
$$
  A=B=D=b=0,\qquad c=1/4,\qquad
  0\le w\le 1/21,\quad y\ge0,\quad 2x^2\le wy,\quad z>0 .             \tag{1}
$$

**Claim.** Near every such tuple there is stable nonzero degree
for the two residuals on a compact rectangle in $j>0,t<0$.
For every sufficiently close center, all nearby general labels
give actual regular A solutions. The upper bounds on $y,z$ and
the lower bound on z in terms of the other labels are unnecessary.

In particular the proof includes the case in which
$P(w/(16y))=0$ for the cubic P in §3. Neither the value nor the
derivative of P at that point is needed.

## 1. Two finite sections

Use the negative g branch of [NEGATIVE-A-32](NEGATIVE-A-32.md) and
the elimination by rows 1 and 3 of (9) in
[SQUARE-SIGNED-32-AUDIT](SQUARE-SIGNED-32-AUDIT.md).
We use $v=-t\ge0$. Denote rows four and two after this elimination
by $\mathcal B(j,v),\mathcal L(j,v)$. The coefficient lists are
obtained by multiplying the columns
$$
              1,\quad 0,\quad v^2/4,\quad -wv^3,\quad
                 xv^4,\quad -yv^5,\quad zv^6
$$
by the lists $(B_i)_{i=0}^6$ and $(L_i)_{i=0}^6$ of the reduced rows.
Here $B_6=r<0$ and $L_6=0$. The elimination determinant is nonzero
on the entire negative branch. There is only one positive zero of
$B_0$, in $(.133,.134)$, with $B_0>0$ to its left and $B_0<0$ to
its right. The [check](tilt_positive_axis32.py) verifies both
properties using the resultant and linear subresultant as before.

At **both** $j=13/100$ and $j=7/50$ the exact inequalities are
$$
 L_0>0,\qquad L_2>1/25,\qquad
 0<L_3,L_4<1/16,\qquad -L_5>1/3.                                   \tag{2}
$$
These signs follow by isolating the negative root of the specialized
quartic, reducing each test modulo that quartic, and checking that
the remainder has no zero on the isolating interval.

The rectangles are in $(v,j)$ coordinates. In each proof the
boundary image under $(\mathcal B,\mathcal L)$ avoids zero and
crosses the ray $\{(0,h):h<0\}$ transversely just once. Thus its
winding number has absolute value one. This suffices for nonzero
degree even if interior intersections are singular.

## 2. The case $w\le64y$

Take $j_0=7/50$. We have $\mathcal L(j_0,v)>0$ for every $v\ge0$.
For $w=0$ this follows directly from $x=0$ and (2). Otherwise
put $d=v\sqrt{y/w}$ and use $|x|\le\sqrt{wy}$. For $v>0$,
$$
 \frac{\mathcal L(j_0,v)}{v^2}>
 \frac1{100}+\frac{w^{3/2}}{\sqrt y}
      \left(\frac{d^3}3-\frac{d^2}{16}-\frac d{16}\right)>0 .
$$
Indeed the factor is at most $8/21$ and the cubic is greater than
$-1/50$ on the nonnegative ray by the Sturm test in the script.

For large positive j the two polynomials have the coefficientwise
leading terms below. Each entry is the leading term of that power
of v if the corresponding label is nonzero.

| Row | $1$ | $v^2$ | $v^3$ | $v^4$ | $v^5$ | $v^6$ |
|---|---:|---:|---:|---:|---:|---:|
| $\mathcal B$ | $-12j^3$ | $5j^3/2$ | $2wj^2$ | $-2xj$ | $4yj^2$ | $-2zj$ |
| $\mathcal L$ | $45j^3/2$ | $-9j^3/2$ | $-21wj^2/4$ | $9xj/2$ | $-9yj^2$ | $0$ |

There is a bounded simple positive root of $\mathcal B$ tending
to $\sqrt{24/5}$. At it $\mathcal L/j^3\to9/10>0$.

If $y>0$, there is just one further positive root, simple and
asymptotic to $2yj/z$. In fact at $v=sj$ the limits after division
by $j^7$ are $4ys^5-2zs^6$ and $-9ys^5$ respectively.
For $v\to\infty,\ v=o(j)$, the positive terms in $j^3v^2$ and
$yj^2v^5$ dominate all the others. The $xjv^4$ term is smaller
than $j^3v^2$ and the $zjv^6$ term is smaller than $yj^2v^5$.
For $v/j\to\infty$ the last term dominates. Thus no other escaping
root is possible.

If $y=0$ then $w=x=0$. At $v=s\sqrt j$ division by $j^4$ gives
$5s^2/2-2zs^6$ and $-9s^2/2$ respectively. The same comparison
of $j^3v^2$ and $zjv^6$ excludes further scales.
In both cases the nonzero limiting roots are simple, with convergence
of derivatives in their scaled coordinates, and $\mathcal L<0$ at the
unique escaping positive root.

Take a finite J large enough for these signs and root counts.
On $j_0\le j\le J$ the side $v=0$ has $\mathcal B<0$. So does a
side $v=M$ with M sufficiently large since $rz$ is strictly negative
and bounded away from zero on this compact interval. The side $j=j_0$
has $\mathcal L>0$. Only the escaping positive root on $j=J$
crosses the specified ray.

## 3. The case $w>64y$

Now $y<1/1344$, $|x|<1/230$, since $x^2\le wy/2<w^2/128$.
Take $j_1=13/100$ and restrict to $0\le v\le2$.
By (2), $\mathcal L(j_1,v)>0$ on this interval, since after
discarding its positive constant and dividing by $v^2$ for $v>0$
one has the strict lower bound
$$
                \frac1{100}-\frac1{16}(2/21+4/230)>0 .
$$
The side $v=0$ has $\mathcal B>0$ for $0<j\le j_1$.
The opposite side satisfies
$$
                 \mathcal B(j,2)<0\qquad(0<j\le j_1).                 \tag{3}
$$

Here are details of the direct certificate for (3). First discard
the negative term $64rz$. The remaining affine form
$$
                B_0+B_2-8w B_3+16x B_4-32y B_5
$$
need only be checked at the eight vertices of
$[0,1/21]\times[-1/230,1/230]\times[0,1/1344]$.
After dividing by j its limit at zero is $-1/16-8x<0$.
For each vertex the script clears the denominators and removes
factors of j and H, both nonzero here. The resultant in g with
the branch quartic has degree 92 or 96 and precisely one root
in $(0,j_1]$. At that root the linear subresultant $ag+b$ has
coefficients of opposite signs by rational interval evaluation.
Hence every candidate has $g>0$, and none is on the negative branch.
This proves (3).

At $j\downarrow0$ the limits on $[0,2]$ are
$$
 \mathcal B/j\to P(v^2),\qquad
 P(s)=3/16-s/16-xs^2/2-3zs^3,\qquad
 \mathcal L\to -v^3(w/16-yv^2).
$$
We have $P(0)>0>P(4)$ and $P'(s)\le-1/16+4/230<0$
for $0\le s\le4$. Thus for sufficiently small fixed $j_2>0$
the side $j=j_2$ has precisely one root of $\mathcal B$ on this
interval, simple and with $\mathcal L<0$ because $w>64y$.
This is the single ray crossing on
$[0,2]\times[j_2,j_1]$.

## 4. Persistence and the qualification on labels

In both cases the compact rectangle may be shortened at its
$v=0$ side so that $v\ge\epsilon>0$ with the same degree.
The strict sign of $\mathcal B$ there persists uniformly by compactness.

Small changes of the center and labels preserve the elimination on
the rectangle. In detail $H,r,\mu,P_*$ and K in the constant-center
calculation are all nonzero, and the quartic pivot is simple on
this compact j interval. The implicit function theorem gives the
nearby root as a function of both $j,t$ and the center parameters
using (8) of [SQUARE-ZERO-32](SQUARE-ZERO-32.md), with
$\alpha=At^2,\ \eta=Bt^3,\ \rho=Dt^4$. Here $\mu=\beta/r$.
All the indicated nonzero quantities stay away from zero after
shrinking the perturbations. The residual boundary image still
avoids the origin, so a solution in the rectangle persists.

At this stage $C=f^3,G=fd_g$ are independent variables. For each
fixed nearby center the incidence proof of NEGATIVE-A-32 §6 applies.
Before eliminating $C,G$, use $j,t,C,G,b,c$ as six free variables.
The rows solve for $w,x,y,z$ with pivots $P_*t^3/2,t^4,t^5,rt^6$.
Exclude $C=0$ and $r^2G+r\nu C=0$. Then the gate variable d of
that note is $d_g=G/\sqrt[3]C$ and
$n=2\mu(r^2G+r\nu C)/P_*\ne0$. Both guards are affine in $C,G$
with constant $3/2$. Their zero sets and the other exclusions
have images of dimension at most five. The critical values of
the semialgebraic projection have dimension at most five as well.
These label images lie in a proper algebraic subset. Thus for
general nearby labels there is a regular actual A solution.
Reflecting the nilpotent variable $l\mapsto-l$ converts the
negative t scale to a positive one, preserving the original
unscaled labels as in NEGATIVE-A-32 §7. In particular
$\eta=Bt^3$ changes sign under this conversion as required.
Ordinary physical persistence follows from §§1–2 of that note.

The degree statement holds also at the exceptional labels.
The passage to regular programs here is for general labels only.
For a compact set of limiting data covered by (1), finitely many
rectangles suffice. If the closure of such a set also contains
$w=x=y=z=0$, [TILT-AXIS-32](TILT-AXIS-32.md) handles that added
point. No upper bound on z is needed in the pointwise proof.

Run `python -B tilt_positive_axis32.py` beside
[square_signed32_check.py](square_signed32_check.py) and
[negative_a32_check.py](negative_a32_check.py) with SymPy and
python-flint. The [replay](tilt-positive-axis32-replay.txt) records
the finite cuts and both endpoint expansions.
