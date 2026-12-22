# When must equal consecutive increments recur?

This concerns both the true real boundary $d$ of MF-25 and the
algebraic boundary $D$. A flat in this note means three consecutive
points on one affine line. The values themselves need not be equal.
We do not assume either sequence eventually has even values or is
eventually convex.

## 1. Unconditional restrictions

Let $F$ be either boundary. The obstruction in
[SECOND-TERM](SECOND-TERM.md) applies to independent outputs, and
the real construction applies to both. Thus, with binary logarithms,
$$
 f(j)=j^2-F(j)=\frac{j^2}{\log j+\log\log j}
                       +O(j^2/(\log j)^2).
$$
In particular $0\le D(j)-d(j)=O(j^2/(\log j)^2)$. This conclusion
alone gives no small fixed list of integer candidates.

Put $t=\log M$ and $p=1/(t+\log t)$.
Uniformly on the integer interval $[M,2M]$,
$f(j)=pj^2+O(M^2/t^2)$. Write
$c_j=F(j-1)-2F(j)+F(j+1)$. Then:

1. Every affine run in this interval has length $O(M/t)$.
   The same bound applies to any run with $c_j\le0$ throughout.
2. Across $M<j<2M$,
   $$
     \sum_j(2-c_j)_+\ \ge\
                 \frac{2M}{t}-O(M/t^{3/2}).                        \tag{1}
   $$
3. The second differences cannot be eventually periodic, even with
   an arbitrary integer period. In particular a fixed repeated list
   of constant-slope run lengths and slope increments is impossible.

For the first assertion take three equally spaced integers $a,a+h,a+2h$
in the run. If the first differences do not increase there, the second
difference at spacing $h$ is nonpositive. The uniform estimate instead
gives $2(1-p)h^2+O(M^2/t^2)$. Take $h$ as large as possible.
For the second assertion put $b=2M$ and $l=\lfloor M/\sqrt t\rfloor$.
Use the weights
$$
 w_j=\min\{1,(j-M)/l,(b-j)/l\}\quad (M\le j\le b)
$$
and zero elsewhere. Twice summing by parts gives the exact identity
$$
 \sum_j w_j(2-c_j)
    =\frac{f(M)-f(M+l)-f(b-l)+f(b)}{l}
    =2p(M-l)+O(M^2/(lt^2)).
$$
Since $0\le w_j\le1$, this proves (1). It avoids differentiating
an asymptotic error term at unit spacing. Finally periodic second
differences of mean $q$ give $F(j)=qj^2/2+O(j)$ by summation.
The leading term forces $q=2$ and the next term excludes the
$O(j)$ remainder.

## 2. Conditional recurrence and the parity alternative

Suppose $F$ is discretely convex throughout $[M,2M]$. Write
$N_i$ for the count of interior $c_j=i$, and $B$ for the count
of odd values of $F$ including the endpoints. Integrality gives
$$
       N_0+B\ \ge\ N_0+N_1/2\
                 \ge\ M/t-O(M/t^{3/2}).                            \tag{2}
$$
Indeed only 0 and 1 contribute to (1). A curvature of 1 forces
the two neighboring values to have opposite parity. Each odd
entry can account for at most two such positions. This proves (2).
One can replace $B$ by the smaller count of either parity.

In particular eventual convexity and eventual evenness force at
least $(1-o(1))M/\log M$ flat centers in **every** sufficiently
large dyadic interval. The same is true when the minority parity
has count $o(M/\log M)$. Slopes must rise again by §1. This
does not force two adjacent flat centers or any specific run
length. There is a local form: on $[M,M+H]$ with
$M/\sqrt{t}=o(H)$ and $H\le M$, replace $b$ by $M+H$ and
choose $l=\lfloor M/\sqrt t\rfloor$. The right side of (2)
becomes $(1-o(1))H/t$.

If convexity is not assumed, (2) holds with
$\tfrac12\sum_{c_j<0}(2-c_j)$ added to the left side and
to the middle expression. Thus a lack of flats is compatible
with the asymptotic expansion via negative curvature, parity
changes, or both.

## 3. Why the integer asymptotics cannot remove the parity condition

Here are two abstract integer sequences, not claimed to come
from circuits. They can follow the same prescribed finite initial
values, with any nonnegative final first difference. Put
$g(x)=x^2/(\log x+\log\log x)$. For $a=1,2$ prescribe increments
at all sufficiently large indices by
$$
 F_a(j+1)-F_a(j)=2j+1
          -a\left\lfloor(g(j+1)-g(j))/a\right\rfloor+C_a .
$$
Choose an integer constant to match the preceding slope. For $a=2$
we may choose the preceding slope even and the preceding value even
when an eventually even sequence is wanted, or reach that parity
with finitely many nondecreasing increments. Since
$g''(x)\sim 2/\log x$, the floor increases by zero or one at each
step for large indices. The derivative estimate follows by writing
$g=x^2/u$ with $u=\log x+\log\log x$,
$xu'=O(1)$ and $x^2u''=O(1)$. Both sequences have
$F_a(j)=j^2-g(j)+O(j)$, a smaller error than used above.

For $a=1$ the only second differences are 1 and 2, so there are
**no** eventual flats. For $a=2$ the second differences are 0
and 2. The number of flat centers in $[M,2M]$ is asymptotic to
$M/\log M$ by subtracting the endpoint floors, so the coefficient
in (2) is sharp. The floor cannot increase twice in two consecutive
steps once $g''<1/2$, so even this example has no eventual
four-point affine block. Finite initial changes cannot affect
these conclusions.

These are consequences and limitations of the established
asymptotic bounds. None proves convexity, eventual parity, or
a new exact degree for MF-25.
