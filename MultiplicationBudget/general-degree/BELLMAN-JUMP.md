# A terminal degree-growth inequality

Use the positive pivot sets, transition charges and notation of
[BELLMAN](BELLMAN.md). This is an optional strengthening. The
default calculation for budgets through eleven does not use it.
Define
$$
 g(u)=
 \begin{cases}
  1 & u\le0,\\
 2^{\lfloor u/2\rfloor}(3/2)^{u\bmod 2} & u>0 .
 \end{cases}
$$

**Lemma.** Consider a degree-$r$ independent output with $m$
effective gates, the last new pivot at most $r$, and both final
factor degrees at most $r$. At a cut after $k<m$ products denote
the maximal degree by $X$ and let $e$ be the path loss through
the cut. The following tests are necessary.
$$
 \begin{array}{ll}
 X\le r:& X\,g\big(2(m-k)-(m^2+1-r-e)\big)\le r,\\
 X>r:& r+3\#\{d\in D:d>r\}\le (m-1)^2+2k+2-e.
 \end{array}                                                     \tag{1}
$$

Write $h_i$ for the high-pivot count after gate $i$ and
$C_i=2i+2-e_i-2h_i$. As in BELLMAN §3, high pivots can never
be lost, and $C_i$ is nonincreasing once $h_i>0$. The last
charge is at least $2h_{m-1}$. It follows that
$r\le(m-1)^2+C_{m-1}-h_{m-1}$, proving the second line.

For the first line, before the first high pivot let $x_i$ be
the current maximum. A gain of two in $C_i$ requires at least
doubling $x_i$. A gain of one multiplies $x_i$ by at least $3/2$.
Negative changes do not decrease $x_i$. Two gains of one cost
at least a factor $9/4\ge2$. Hence
$$
             x_j\ge X\,g(C_j-C_k)
$$
throughout this range. Put $C_* = r-(m-1)^2+2$.
The argument of $g$ in (1) is precisely $C_*-C_k$.
If the whole program has no high pivot then $C_m\ge C_*$ by
BELLMAN (3). The growth estimate applies including the final
step and proves (1).

Otherwise let $u$ be the index of the first high pivot.
It suffices to show $C_{u-1}\ge C_*$, since $x_{u-1}\le r$.
At the first high pivot $C_u\le C_{u-1}$ and afterward the same
monotonicity holds. The terminal budget already implies the claim
if $h_{m-1}\ge2$, or if $h_{m-1}=1$ and the final loss is at least
three. This leaves one high pivot $Y$, final loss two, and both
final factors of degree $x$, the largest low pivot. We must have
$Y=2x$. Indeed $Y$ was created with factors of degrees at most $x$,
so $2x\ge Y>r$. The last product of degree $2x$ must be canceled,
which forces $Y=2x$. In particular both factors creating $Y$
already had degree $x$.

All products strictly between the creation of $Y$ and the last
gate have degree either $Y$ or at most $x$, by the final pivot set.
In the former case both operands have degree $x$ and the new pivot
is at most $x$. The row $x+1$ is missing and greater than this
new pivot. The degree-one coordinate gives an additional forced
loss beside the two high coordinates. Here $x>1$ since $r\ge3$.
Consequently $C_{m-1}\le C_{u-1}-1$ as required.

In the remaining case all intermediate products have degree at
most $x$. Their factors can be taken in the earlier space without
the unique high direction, since every other register has degree
at most $x$. Move the creation of $Y$ just before the last gate,
leaving the whole prefix through $u-1$ unchanged. The last two
products now both have their inputs in the space after $m-2$ gates.
Call its loss $e'$ for this ordering. The intervening low-only
gates satisfy
$$
               2(m-2)+2-e'\le C_{u-1}.
$$
In fact the maximum is already $x$, so no intervening step can
gain in this quantity. The parallel rank bound of BELLMAN §4
costs at most $4n-4$ for $n=m-1\ge2$, using
$f(n,\min(4,n))\le4n-4$. Thus
$$
 r+1\le (m-2)(m-3)-e'+m+4(m-1)-4=m^2-2-e'.
$$
Rearranging gives $C_*\le2(m-2)+2-e'\le C_{u-1}$. This argument
uses the reordering only before the *first* high pivot is reached
in the growth estimate. It never charges a matrix saving twice.

For a bound $r\ge L\ge3$ retain the high-final-factor alternative
of BELLMAN §3. In the second line of (1) it suffices to test $L$
and the old pivots between $L$ and $X$. In the first line use
$r_*=\max(L,X)$ and require $r_*\le m^2+1-e$. If the argument of
$g$ at $r_*$ is positive, the ratio $g(r+c)/r$ is nondecreasing
over the subsequent integers, since consecutive factors are at
least $4/3$. Otherwise the test is automatic at $r_*$. These
rules are implemented by the optional flag `--jump`.

## An outer check at twelve products

Running `python -B bellman.py 12 129 30000 --jump` gives the
successive table widths
$$
    1,1,2,6,19,49,182,719,2645,9074,25770,20963 .
$$
The only possible last degrees are 129 and 130 at the single-step
relaxation, with 47 and 2 transitions. After the length-two matrix
test these counts become 10 and 0. After the length-three test
there are none. Shorter programs have already been excluded by
the independent eleven-budget calculation. Hence
$d_{\rm alg}(12)\le128$.

On the other side the word
$$
 (1,1),(2,2),(4,2),(6,1),(7,7),(14,7)^2,(21,21)^2,(42,42)^2,(84,42)
$$
in the conventions of BELLMAN §5 gives degree 126. The same seed
with modulus 257 gives 132 columns and rank 127. The probe mode
checks this example as well. This first construction gives $126\le d_{\rm alg}(12)\le128$. The [two triples](TWELVE-FORWARD.md) improve the lower bound to 128.
