# Centering two real factors at once by changing a single odd coefficient

Let $n=a+b$ with $a,b$ positive even integers. All polynomials
in this note are real. A monic polynomial is centered if its
next coefficient is zero. Fix an odd positive integer
$j<\min(a,b)$ and put $p=n-j$.

**Theorem.** Prescribe every coefficient of a centered monic
polynomial of degree $n$ except the coefficient at $X^j$. For
every row below with nonzero degree, one can fill in that entry
so the result is a product of centered monic factors of degrees
$a$ and $b$. This holds also at arbitrary multiple-root targets.
The table concerns **ordered factors**, meaning first the factor
of degree $a$, then the factor of degree $b$.

More generally write $P,Q$ for the monic factors. Permit a
continuous correction $R(P,Q)$ in the product equation. If its
coefficient at every prescribed slot $i$ has smaller growth than
weight $n-i$ in the sense of §1, the same conclusion holds, with
the same degree. In particular a fixed bounded set of extra
parameters may be used in lower-weight polynomial corrections.
At regular values with differentiable corrections there are at
least the absolute degree many different ordered solutions. No
claim of distinct solutions is needed at critical values.

| $n$ | $a$ | $j$ | Positive packets | Negative packets | Degree |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 8 | 1 | 908 | 912 | $-4$ |
| 32 | 12 | 1 | 3995 | 4013 | $-18$ |
| 44 | 20 | 1 | 323232 | 323414 | $-182$ |
| 56 | 24 | 1 | 15206526 | 15215229 | $-8703$ |
| 32 | 8 | 3 | 909 | 911 | $-2$ |
| 32 | 12 | 3 | 3994 | 4014 | $-20$ |
| 32 | 16 | 3 | 6435 | 6435 | $0$ |
| 44 | 8 | 3 | 3653 | 3662 | $-9$ |
| 44 | 12 | 3 | 37249 | 37364 | $-115$ |
| 44 | 20 | 3 | 323230 | 323416 | $-186$ |
| 56 | 8 | 3 | 10231 | 10244 | $-13$ |
| 56 | 12 | 3 | 188104 | 188636 | $-532$ |
| 56 | 20 | 3 | 6557464 | 6565646 | $-8182$ |
| 56 | 24 | 3 | 15206155 | 15215600 | $-9445$ |
| 56 | 28 | 3 | 20058300 | 20058300 | $0$ |

[A second implementation](packet_crosscheck.py) uses Arb enclosures
of cosines with dyadic rounding and an alternating split. It gives
the same degrees, with every tested outer sum separated from zero
by more than $10^{-9}$. [Both logs](packet-replay.txt).
For equal degrees the ordered count cancels. The
[unordered theorem](UNORDERED-CENTERING.md) recovers a nonzero
real parity for the 16 plus 16 split at both $j=1$ and $j=3$.

For MF-25 the slot $j=1$ is always available by free final
readout. This removes a row of a *real factorization* problem
without imposing any condition on the roots of the target. It
does not by itself construct the registers supplying either
factor. Slot 3 is generally not free. The parity of the packet
count alone would miss the nonzero even degrees at 32 and 44.

## 1. The map and its properness

Let $P=X^a+\sum_{i<a}P_iX^i$ and $Q=X^b+\sum_{i<b}Q_iX^i$.
Use all $n$ coefficients, first those of $P$ and then those
of $Q$, in decreasing powers. Use this ordered map:
$$
  \Phi(P,Q)=\big( ([PQ]_i)_{n-1\ge i\ge0,\ i\ne j},\ P_{a-1}\big).
                                                                    \tag{1}
$$
All nonleading entries are included except at $j$. In particular
setting the first and last entries to zero centers both factors.

Give the inputs weights $a-i,b-i$, respectively, and use the
radius
$$
       L=\max_{i<a,k<b}\big(|P_i|^{1/(a-i)}, |Q_k|^{1/(b-k)}\big).
$$
The first $n-1$ output weights are $n-i$ and the last weight is
one. Permit continuous changes to (1) which are $o(L^w)$ in each
coordinate of weight $w$ as $L\to\infty$. When keeping the same
centering convention, leave the first and last coordinates
unchanged. In particular this is permitted for any added
$[R(P,Q)]_i$ of strictly smaller polynomial weight in a product
slot. Uniform bounds in this definition give uniform properness
over compact parameter sets.

Use the following finite condition on $p,a,j$. Let $\mathcal U$
be the set of complex $p$th roots of 1. For each conjugation-stable
selection of $k$ of them with $a-j\le k\le a$, require that
their sum be nonzero. Call this the packet condition. For prime $p$
it follows from $1\le k\le a<p$ and irreducibility of the prime
cyclotomic polynomial. The condition is checked directly in §3,
including the nonprime $p=55$ in the table.

Under this condition (1) has only the pair $(X^a,X^b)$ above the
origin. Indeed a product over zero is $X^n+cX^j$. For $c\ne0$
its nonzero roots are the $p$th roots of unity scaled by the
real $p$th root of $-c$. Every real first factor has a nonzero
sum of its roots by the packet condition, contrary to $P_{a-1}=0$.
For $c=0$ the assertion is immediate. To see properness even after
the corrections, suppose there is an escaping sequence with bounded
output. Divide inputs by their weight powers of $L$ and take a
limit on the compact unit surface. Dividing the outputs by the
corresponding weight powers makes the changes disappear, leaving
a zero of the unperturbed map on that surface. This is impossible.
The same argument proves properness of the straight-line homotopy,
so the Brouwer degree is unchanged.

## 2. Computing the sign at infinity

It suffices to compute (1) without corrections. Prescribe all its
product slots from $X^n+1$, and let the last coordinate tend to
positive infinity. Equivalently we are studying ordered real
factorizations
$$
                      PQ=X^n+1-tX^j .                            \tag{2}
$$
For bounded $t$ all roots are bounded, including at multiple-root
parameters, hence so are all monic factors. Only the two tails in
$t$ can contribute to a sufficiently large last coordinate.

At $t>0$ large, $p$ roots have the form
$t^{1/p}(\omega+o(1))$, $\omega^p=1$, and the other $j$ have
the form $t^{-1/j}(\xi+o(1))$, $\xi^j=1$. Substitute the indicated
scale in (2) and apply the implicit function theorem at the
nonzero simple limiting roots. These lists are disjoint and exhaust
the $n$ roots. They are real analytic in fractional powers of
$1/t$ after extracting the indicated factors. Each list contains
one real root and the rest come in nonreal conjugate pairs.
For $t<0$ the lists are the negatives of those at $-t$, by
$X\mapsto-X$.

A real packet is a conjugation-stable choice of $a$ roots from
the two lists. At $t>0$ call its sign the sign of
$$
              C=-\sum_{\text{chosen outer roots}}\omega .
$$
By hypothesis $C\ne0$. Its first factor has
$P_{a-1}=t^{1/p}(C+o(1))$ and derivative
$t^{1/p-1}(C/p+o(1))$. This follows by the convergent fractional
power expansions. At $t<0$ the corresponding first coefficient
is its negative at $-t$, with the **same derivative sign**.
Thus a sufficiently large positive value of $P_{a-1}$ is met
exactly once by every packet, on the positive tail when $C>0$
and the negative tail when $C<0$.

To check orientation, first use the auxiliary map with last
coordinate $t=-[PQ]_j$ in place of $P_{a-1}$. The ordinary
multiplication Jacobian, in descending powers, has columns the
shifts of $Q$ followed by those of $P$. Its determinant is the
Sylvester resultant, with interchange sign $(-1)^{ab}=1$.
Moving row $j$ to the end and negating it contributes
$(-1)^{j+1}=1$. Every selected real factorization on either tail
has **positive** resultant. The only two real roots must either
both lie in $P$ or both lie in $Q$ because the degrees are even.
Thus no cross difference between two real roots occurs. The
remaining differences pair with their conjugates, giving strictly
positive products. The resultant never vanishes there because
the roots are simple and disjoint.

It follows by the chain rule that the Jacobian sign for (1)
is the sign of the derivative just computed. Consequently
$$
                       \deg\Phi=N_+-N_- .                        \tag{3}
$$
Here $N_++N_-=\binom{n/2}{a/2}$: one selects pairs from the
$(n-2)/2$ conjugate pairs and the single pair of real roots.
Truncating the proof to parity would erase the derivative signs.
No continuation of individual packets through real-root changes
was used. Properness and invariance of degree transfer the result
from one regular value near infinity to every target, even when
$P$ and $Q$ have a common factor. No winding or sign at a
singular preimage is being inferred from a resultant there.

For context, at any square-free real monic polynomial, the number
of monic real ordered factorizations of degrees $a,b$ is congruent
to $\binom{n/2}{a/2}$ modulo two. Indeed if there are $r$ real
roots, take the degree-$a$ coefficient of
$(1+x)^r(1+x^2)^{(n-r)/2}$ modulo two. This fact alone does not
give a centered factorization or the signed count (3).

## 3. Integer verification

The [script](cyclic_packets.py) uses only integer arithmetic.
It counts the packets by splitting the $(p-1)/2$ outer conjugate
pairs into two lists and sorting the subset sums for each
cardinality. If both real roots are chosen set $r=1$, otherwise
$r=0$. If $i$ of the $(j-1)/2$ inner conjugate pairs are chosen
there must be $a/2-r-i$ outer conjugate pairs, with multiplicity
$\binom{(j-1)/2}{i}$. A positive packet has the sum of the outer
pair values strictly below $-r$. The script checks a gap from
equality for every such sum. These are exactly the packet
conditions of §1, since any possible number of selected inner
roots from 0 through $j$ is allowed and parity determines the
real root choices.

For completeness put $C_0(x)=2,C_1(x)=x$ and
$C_k(x)=x C_{k-1}(x)-C_{k-2}(x)$. Then
$C_k(2\cos t)=2\cos(kt)$ and the roots of
$1+\sum_{k=1}^{(p-1)/2}C_k(x)$ are precisely the outer pair
values $2\cos(2\pi k/p)$. They are distinct. With $S=2^{72}$,
the initial integer bracket divided by $S$ in the script contains
only the largest root. Indeed
$$
 2-2\cos(2\pi/p)<40/p^2,\qquad
 2-2\cos(4\pi/p)\ge64/p^2 .
$$
The second inequality follows from $\sin x\ge2x/\pi$ on
$[0,\pi/2]$. The rounding error in the lower endpoint is less
than $24/p^2$ for every entry of the table. Integer bisection
keeps a bracket of width $1/S$. On $[-2,2]$ the derivative of
$C_k$ has absolute value at most $k^2$ by the sine formula.
Thus evaluating the polynomials at the lower endpoint and rounding
down in units of $1/S$ costs at most $k^2+1$ units per pair.
The sorted counts include the sum of all these error allowances.
Run `python -B cyclic_packets.py` with assertions enabled.

The single-coefficient test has a real restriction. At $(n,j)=(56,1)$
there are zero packets for $a=12,20$. For 12 take a conjugation-stable
11-gon inside the 55 roots and the one inner root. For 20 take
two nonreal conjugate pairs of disjoint 5-gons among the 55 roots.
The resulting product over zero in (1) has a nontrivial real
factorization with both factors centered, so dilation itself
violates properness. These entries are not in the $j=1$ table.
