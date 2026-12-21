# Both real sign tests can fail while the target and all fixed quotients are regular

Use [MIXED-25](MIXED-25.md) for the bases and the two
discriminants $\chi,\Delta$. We keep track of a **specified**
real seventh space $W$ belonging to the complex inverse of a
real degree-56 target. The space is considered before multiplying
the final pair. All the assertions about a quartic readout are on
the centered monic slice. On restoring other coordinates the
particular $W$ is transported with the input.

**Theorem.** All four pairs of signs of $(\chi,\Delta)$ occur
on real open sets of general targets with such a space $W$.
One can prescribe any general real triple of centered logarithmic
drops $2,3,5$ of the target, using relatively open sets.
In each case one can require the following simultaneously:

1. The target has two actual regular eight-product programs of
   history 55, with opposite second-space quartic slopes.
2. In the full degree space every member of any prescribed finite
   lists of degree-32 and degree-44 quotients as in
   [REAL-QUOTIENTS](REAL-QUOTIENTS.md) has a regular real program
   at its algebraic budget. All three degrees can have their
   smaller typical costs simultaneously.
3. Unless both signs are positive **no history** can realize this
   target using the specified real $W$ as its seventh space.

There is also a transverse change of $\chi$ on a real analytic
inverse branch of the spaces while $\Delta>0$, with both
history-55 competitors still available on a whole neighborhood.
Compare the different behavior at a zero leading half-difference
in [MIXED-TERMINAL](MIXED-TERMINAL.md).

## 1. The two independent choices

Let $V^+=\langle T,H,Q,S,X\rangle$ when modifying the sixteen,
and let $E^+=\langle Q,S,X\rangle$. Choose real polynomials
$$
   m\in P+V^+,\quad n\in T+\langle H,E^+\rangle,\quad
   a\in\alpha T+\langle H,E^+\rangle,\quad
   b\in(1-\alpha)H+E^+ .
$$
Use a real $t$ and set
$$
       A=mn+t ab,\qquad B=mb+na,\qquad W=V+\langle A,B\rangle .
$$
Then $A,B$ are monic of degrees 28 and 24, and
$$
         A\pm\sqrt t B=(m\pm\sqrt t\,a)(n\pm\sqrt t\,b).            \tag{1}
$$
On $t\ne0$ this describes the general mixed pair over the complex
numbers: average the two monic operand lists and divide their
differences by the leading coefficient of the difference of their
products at 24. This recovers $a,b$, and one fourth the square
of that coefficient is $t$. Thus $t$ has the sign of $\chi$
on the general real locus, by the quadratic gcd of MIXED-25 §2.

For the last pair choose independent shifts in
$$
          N=(A+pB+U)^2-\Delta (B+Z)^2+w,\qquad U,Z,w\in V .         \tag{2}
$$
There are 55 parameters: 14 in the first five gates,
$9+8+1$ for the middle pair, and $2+3\cdot7$ in (2).
On $t\Delta\ne0$ the map has full rank generically. Indeed
after taking both square roots it is an invertible change from
the ordered chart in [MIXED-SCALAR §1](MIXED-SCALAR.md).
Thus each real open sign sector meets the full rank set, as
well as any finite list of nonempty Zariski open conditions on
the chart. This produces real open sets of targets with the
specified signs at the selected spaces.

For the fixed-head assertion, use the logarithmic triples
of MIXED-25 §5. Direct multiplication gives
$$
                  [N]=4[H]+4[L]+2[M].
$$
Terms added at drop four have no term at the next degree.
The equation solves for $u,v,w_3$ of $H$ with constant nonzero
diagonal, independently of both signs. Here $w_3$ denotes the
octic cubic coefficient. In these coordinates the finitely
many open conditions used above remain nonempty Zariski open
on every general triple by taking their defining polynomials
in the remaining parameters. Both signs remain free on such a
fiber. The full rank condition now gives relative openness.

## 2. Excluding alternative histories on the very same space

At a general target any solution must come from the 32 histories
of [EIGHT-FLAGS](EIGHT-FLAGS.md). The degree set of $W$ is
$$
                   0,1,2,4,8,12,16,24,28 .
$$
A terminal degree 56 requires two factors of degree 28 here.
In the [history table](eight-flags-replay.txt) the only other
dominant possibility with this degree set is history 24. It
builds a degree-24 product from two twelves before producing the
sixteen. Its monic degree-24 representative would have coefficient
$2T_{10}$ at degree 22: both monic twelve factors differ from
$T$ by elements of degree at most eight.
But for our space,
$$
                B_{22}-2T_{10}=(1-\alpha)(f-d)\ne0
$$
generically by (1), as also follows from MIXED-25 (8).
All monic representatives at 24 have the same row 22, and
the twelve is intrinsic in the filtration. Thus only history
25 remains, and the two signs in MIXED-25 are decisive on $W$.
This comparison uses all histories at a general target. It
does not restrict the chosen space of a competing program.

## 3. A transverse sign change with two real competitors

Use the convention of MIXED-TERMINAL with both last factors having
zero constants and the readout ranging over $W$. In the seed
sequence of MIXED-SCALAR, use the first 14 parameters there and
the local chart (1) with the following zero-based ordering.

* Rows 14 through 22 are the old shifts of $m,n$ in the displayed
  orders, using $V^+$ as defined in §1 and $(H,Q,S,X)$.
* Rows 23 through 27 give $a$ on $V^+$, with $\alpha$ the first
  coefficient. Rows 28 through 30 give the shifts of $b$ in
  $E^+$. Set row 31 to $t=0$.
* Take two last monic inputs $A+\beta B$ plus shifts on
  $(P,T,H,Q,S,X)$ using rows 32 through 38 and 39 through 45.
  Rows 46 through 54 form the readout on $(A,B,P,T,H,Q,S,X,1)$.

The coefficient Jacobian has determinant 26 modulo 1009 at
this collision, so a real analytic local inverse in these
coordinates exists at general real points of $t=0$. The two
last $\beta$ values are distinct generically, keeping the
last sign positive. The middle cubic degenerates simply.
Indeed writing $a=\alpha T+\gamma H+\cdots$, the cubic
for $A+\lambda B$ is
$$
      (1-\alpha)(t-\lambda^2)(\gamma-\alpha z(\lambda)),
$$
where $z(\lambda)$ is the coefficient on $PH$ as in
MIXED-25 §2. This is the interpolation formula there with
positions $\pm\sqrt t$, or follows by expanding the two
products. Both $\alpha(1-\alpha)$ and
$\gamma-\alpha z(0)$ may be kept nonzero at $t=0$.
Thus its discriminant has a simple zero and $\chi$ has the sign
of $t$ on either side. The prescribed space loses its two real
product positions on moving into $t<0$.

For **all signs**, including this crossing, an arbitrary
addition of $a_4X^4$ is made entirely in the free final readout.
It leaves $W$, the two signs and the Jacobian ranks unchanged,
since the readout on $X^4$ has a constant coefficient column.
By [QUARTIC-56](QUARTIC-56.md) choosing $|a_4|$ sufficiently
large provides two actual regular history-55 programs with
opposite slopes. These competitors use different spaces from
the prescribed $W$ by their degree sets. The full open
neighborhood conclusion follows from their regularity.
To impose the quotient conditions on this same open set,
translate the selected upper target sufficiently far as in
[AFFINE-GAPS §1](AFFINE-GAPS.md), transporting all programs.
Remove the nowhere dense lower-budget closures by the open
projection argument there. The conclusions hold also with
a general prescribed normalized head: that head and the
translation, leading coefficient and remaining centered rows
are independent coordinates, so proper algebraic exceptions
remain proper for a general head by the same coefficient
argument as in §1.

[Exact replay](mixed-25-replay.txt) covers the quoted ranks,
including the rank at $t=0$. [The independent check](mixed_terminal.py)
uses powers of $X^{57}$ to separate derivative orders in the
monic output without an interpolation step. It also obtains rank 27
of the degree-six matrix on a different basis, evaluating its
forms on a triangular grid instead of extracting their monomials.
This proves real
competition on nonempty open sets. It leaves open whether all
the competing spaces can fail together on some other open set.
