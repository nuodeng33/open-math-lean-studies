# A dimension-independent upper bound at the three boundary degrees

Use $r=32,44,56$ with the Euclidean worst-error game of [WORST-ERROR](WORST-ERROR.md).
Assume the chosen family has the properties of §3 there. Assume
also that every centered monic polynomial with $Y_{r-3}=0$ is
in its closure, and that the closure is invariant under nonzero
output scaling and affine changes of input.

These hypotheses hold at each of the histories in
[the third-drop theorem](THIRD-DROP.md) and for unions containing
at least one indicated history at their degree.

**Claim.** The worst squared error is strictly below $3/8$.

Here is a proof using only two linear sections of the centered
hyperplane after translation and one translated family of binomials.
All terminating decimals in the estimates are exact rationals.

Suppose $E^2\ge3/8$. Divide a maximizing unit vector by $E$ to get
a vector at distance one, of squared norm at most $8/3$. By output
sign and reflection write its coefficients from the leading end
as $(a,b,c,d,L)$ with $a>1$ and $b\ge0$. A tail such as $L$ is
given the Euclidean norm. Since the uncentered binomials on the
leading and either of the next three entries lie in the closure,
$$
    a^2+\max(b^2,c^2,d^2)\le 5/3 .
$$
Setting $b=d=0$ gives a point in the closure, so $b^2+d^2\ge1$.
It follows that
$$
   1<a\le\sqrt{7/6}<1.081,\qquad
   .577< b, |d| <.817,\qquad c^2+\|L\|^2<2/3.                    \tag{1}
$$

Write $\alpha=(r-2)/r$ and $\kappa=(r-1)(r-2)/(3r^2)$.
Thus $.9375\le\alpha<.965$ and $.302<\kappa<.316$.
For every $t$ the closure contains the linear subspace
$$
             b'=t a',\qquad d'=\alpha t c'-\kappa t^3 a' .
$$
Indeed the centered coefficient at drop three vanishes by the
binomial formula, and the case $a'=0$ follows by continuity.
Orthogonalizing the two defining rows gives
$$
 1\le
 \frac{(b-ta)^2}{1+t^2}+
 \frac{\big(d-\alpha t c+\kappa t^3(a+tb)/(1+t^2)\big)^2}
 {1+\alpha^2t^2+\kappa^2t^6/(1+t^2)} .                          \tag{2}
$$

At $t=1/2$ the last summand inside the squared numerator is
between zero and $.048$. If $cd\ge0$, (2) is impossible since
its right side is below $.317^2/1.25+.865^2$. If $d<0<c$ use
$t=2$. The correction inside that numerator is between $1.04$
and $1.38$, so the right side is below
$1.585^2/5+1.36^2/5.68<1$.

It remains to treat $d>0$ and $c=-C<0$. At $t=1/2$, (2) gives
$$
 d+.483C > A(b):=1.056-.453(b-.5)^2 .                           \tag{3}
$$
Indeed the square root of the second denominator is above $1.104$
and $\sqrt{1-.8v^2}\ge1-.41v^2$ for $|v|\le.317$.
In particular $C>.4$ and $\|L\|<.712$ by (1).

Use the available polynomial
$$
        a(X-1/(2r))^r+(b+a/2)(X-1/(2r))^{r-1} .
$$
Its coefficients are $(a,b,-P,Q,L_*)$ with
$$
 \begin{aligned}
 .4<P&=\tfrac{r-1}r(b/2+a/8)<.544,\\
 .103<Q&=\tfrac{(r-1)(r-2)}{r^2}(b/8+a/24)<.148 .
 \end{aligned}
$$
The absolute entry at drop $k\ge4$ is bounded by
$(b+(1-1/k)a/2)/(2^{k-1}(k-1)!)$. The ratio of successive
bounds is at most $1/6$, so
$\|L_*\|\le (b+3a/8)\sqrt{36/35}/48<.026$.
Comparing distances to this polynomial now gives
$$
 b^2+2CP-P^2+2dQ-Q^2
 \le 2/3+2(.712)(.026)+.026^2<.705 .                            \tag{4}
$$

For a lower bound replace $C$ by $(A(b)-d)/.483$ using (3).
The resulting expression decreases in $d$ with $P,Q$ fixed,
so one can then put $d=.817$. Now $2dQ-Q^2>.157$.
If $b\le.65$, the substituted value for $C$ exceeds $.473$
and $P<.461$, giving a lower bound
$1/3+.4(.946-.4)+.157>.705$ for (4).
If $b>.65$, the substituted value exceeds $.4$ and the lower
bound is $.65^2+.544(.8-.544)+.157>.705$. Both contradict (4).

## A stronger comparison using nondominant histories at 44 and 56

For the **full** lists at 44 and 56 one has $E^2<1/3$.
Here the nondominant programs participate in the error estimate,
even though they may be dropped for a zero-error decision.

All polynomials
$$
           X^{n-4}(X^4+tX^3+uX^2+vX+w)
$$
are actual outputs. First form $X^2$ and $Q=X^4+tX^3$.
For $n=44$, form $X^5=X(Q+t^2X^2)-tQ$, then square
three times to reach $X^{40}$. The final product gives
the target with seven products. For $n=56$, form
$$
           X^6=(Q+(t^2/2)X^2)(X^2-tX)+(t^2/2)Q .
$$
Then form $X^{12},X^{13},X^{26},X^{52}$ successively and
use the last product. These are eight products. All entries
in $\Pi_2$ can be added for free.

If $E>0$ at a unit maximizer, its leading coefficient has
square strictly greater than $E^2$. Its squared mass on the
two entries $n-1,n-3$ is at least $E^2$ by the third-drop
hyperplane. Its squared mass **below** $n-4$ is at least
$E^2$ by the preceding construction. The three groups are
disjoint. This proves the strict bound without optimizations
over the degree histories.

Finally for all three full lists any unit maximizer of positive
error has $\beta\ne0$ and exact degree. The four points obtained
by reflection and output negation are distinct. In the centered
monic slice any gap component has a fixed sign of $\beta$
and its reflected component has the opposite sign. The
[nearest-point result](SEVENTH-DROP.md) puts all the closest
outputs in the same strict sign region as the target.
