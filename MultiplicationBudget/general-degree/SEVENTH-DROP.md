# No nearest point on the entire third-drop hypersurface

For each of $(m,n)=(6,32),(7,44),(8,56)$ take the full same-degree
closure $K$ in the ordinary coefficient space $\Pi_n$.
Use the notation of [the third-drop theorem](THIRD-DROP.md).
For an uncentered polynomial of exact degree $n$, let $\beta,\gamma,\chi$
be the centered **monic** coefficients at $n-3,n-5,n-7$. Thus in
terms of its four top entries $(a,b,c,d)$ in descending order,
$$
       \beta=\frac d a-\frac{n-2}{n}\frac{bc}{a^2}
               +\frac{(n-1)(n-2)}{3n^2}\frac{b^3}{a^3}.
$$
Let $\Sigma=\{\deg Y=n,\ \beta=0\}$. It is a smooth hypersurface
and $\Sigma\subset K$.

**Theorem.** For **every** $p\in\Pi_n$ with positive Euclidean
distance to $K$, every closest point $z\in K$ satisfies
$$
                 \deg z=n,\qquad p_n z_n>0,\qquad
                              \beta(p)\beta(z)>0.                  \tag{1}
$$
In particular no exterior ball can touch $K$ on $\Sigma$,
even where the fifth and seventh drops both vanish. The theorem
also holds for any intermediate closed attainable set between
the closure of the indicated history below and the full $K$.
For the full result it does not matter which program or
unbounded sequence supplies a closest point. Every positive-error
unit extremizer and **all** of its contacts are on the same strict
side of the centered third-drop equation.

The main additional input beyond coverage of $\Sigma$ is to
resolve the case $\gamma=0,\chi\ne0$. This uses real solutions
at both signs of the ratio of the third and seventh drops.

## 1. A second region, with two separate real signs

Use B at 32, the unique dominant history at 44 and history 39
at 56. With $R$ as in THIRD-DROP, the following gives regular
true programs:
$$
       0<|\beta|R^{18}\le2^{-229}|\chi|^3,\qquad
                 \gamma^2\le2^{-227}|\beta\chi|.                    \tag{2}
$$
In particular for fixed $\chi\ne0$, at $\beta=\gamma=0$ every
direction transverse to $\Sigma$ enters the regular image
on both sides for small displacements. More generally this is
true along any differentiable curve crossing transversely:
$\gamma=O(|\beta|)$ while $R$ stays bounded. A possible
open gap approaching this locus must satisfy, locally,
$$
       2^{-227}|\beta\chi|<\gamma^2
                          <2^{71}|\beta|R^7 .                      \tag{3}
$$
It must approach tangentially. This does not exclude a cusp with
the indicated rates.

For the proof use the same polynomial maps $G_\omega$ as in
[the common construction](THIRD-DROP.md#1-the-change-of-scale-in-the-odd-coordinates).
The following six inverses are certified in §3. In each row there
are two constants $c_+,c_-$ of the respective signs, with
$1/32<|c_\pm|<8$. For either choice there is regular inversion on
$$
    |\omega|\le 2^{-170},\qquad
    \|y-(e_{n-7}+c_\pm e_{n-3})\|_\infty\le 2^{-112}.              \tag{4}
$$

| History | $c_+$ approximately | $c_-$ approximately |
|---|---:|---:|
| 32 B | 1.61976 | −0.69812 |
| 44 | 1.73040 | −0.07186 |
| 56 history 39 | 1.28909 | −1.75997 |

Here the two drops differ by four. The sign operation on the
first odd variation used for drops three and five preserves
their ratio in this case. We therefore use two actual certificates.

Scale to $R=1$. Choose $c$ of the sign of $\beta/\chi$ and let
$s^4=\beta/(c\chi)$ with $s>0$, $t=s^7\chi$.
Then $s^2\le2^{-112}|\chi|$ by (2), and $0<t^2\le2^{-784}$.
In the coefficient vector of $s^nY(X/s)$ divide the odd entries
by $t$. The two specified rows in (4) are exact. At $n-5$ the
squared entry is $|c|\gamma^2/|\beta\chi|\le2^{-224}$.
Every other active entry is bounded by $s^2$ or $s^2/|\chi|$
as appropriate. Apply (4), restore the four free coefficients
and undo the scaling. This proves (2).

## 2. Excluding a touching ball

If $p\notin K$, then $p$ has exact degree by
[the degree-drop face](BOUNDARY-AXES.md). In fact
$\operatorname{dist}(p,K)<|p_n|$ by varying just the leading
entry of its truncation towards $p_n$. Every nearest point $z$
thus has exact degree and the same leading sign. Along the segment
from $p$ to $z$ the leading sign is unchanged. The segment up to
but excluding $z$ misses $K$, hence avoids $\Sigma$. It suffices
to rule out $z\in\Sigma$.

At such a $z$, the vector $p-z$ is normal to the whole smooth
hypersurface $\Sigma$ by minimality. In particular
$$
                       \langle p-z,X^{n-3}\rangle\ne0               \tag{5}
$$
since $\partial\beta/\partial d=1/a$. The normal is supported
on the four top coefficients. We keep the leading entry and
translation fixed, so a change in one centered monic coefficient
at $i$ adds a fixed monic power of the translated variable times
the leading coefficient. This is a linear change with constant
norm factors at $z$. We make no assumption that normalization
preserves the Euclidean metric.

If $\gamma\ne0$, $z$ is an interior point of $K$ by THIRD-DROP.
If $\gamma=0,\chi\ne0$, perturb only the centered third drop
by either sign of a sufficiently small amount. Both outputs
belong to $K$ by (2). By (5) one reduces the squared distance.

It remains to consider $\gamma=\chi=0$. In the centered monic
coordinates prescribe $\gamma=\epsilon>0$ and
$\beta=c\epsilon^{7/4}$, leaving all other entries unchanged.
Here $c$ may have either sign and be fixed at one of the
corresponding third-drop centers in (3) of THIRD-DROP.
Indeed take $s^2=\epsilon^{3/4}$ and $t=s^5\epsilon$.
After scaling and division the third and fifth drops are exactly
$c,1$. The seventh drop is zero. Lower odd entries are
$O(s^4/\epsilon)=O(\epsilon^{1/2})$ and all even perturbations
are $O(s^2)$. This proves attainment for either sign, without
assuming (1) of THIRD-DROP in this range.
Let $\Delta z$ be the resulting change in the original
coefficients. The fifth drop has zero pairing with $p-z$,
whereas by (5) one of the signs makes
$\langle p-z,\Delta z\rangle$ a fixed positive multiple of
$\epsilon^{7/4}$. Now
$$
   \|p-z-\Delta z\|^2-\|p-z\|^2
           =-2\langle p-z,\Delta z\rangle+O(\epsilon^2)<0 .
$$
This is the last contradiction. It proves (1) on **every**
closest point, with no smoothness hypothesis on $K$.

A consequence for the [contact theorem](WORST-CONTACT.md) is that
both the nearest directions and the entire open empty ellipsoid
at a positive maximum avoid $\Sigma$. Its closed solid ellipsoid
also avoids $\Sigma$, since a point of $\Sigma$ on that boundary
would be a contact. This allows estimates on a single sign
chamber, including the boundary of that particular empty ellipsoid.
It does not prove that every open gap stays a positive distance
from $\Sigma$.

## 3. Reproducible certificates

All [six seed rows](seventh-drop-seeds.txt) give the degree, sign
and integer coordinates in units $10^{-16}$, using the same orders
as THIRD-DROP. For finding the centers the row $n-3$ is first
replaced by a scale equation. Coordinate 19 for 32 and for
the negative branch of 44, or 24 otherwise, is set to $-1$.
It is freed again for verifying the entire map.

* [Integer verification](seventh_drop.py) uses six dyadic Newton
  proposals, and chooses the dyadic constant printed over $2^{224}$
  from the omitted row. On a parameter box of radius $2^{-64}$
  it tests the complete derivative with no row deleted.
  With $|\omega|\le 2^{-150}$, the preconditioner has norm
  below $2^{30}$, center correction below $2^{-100}$ and
  derivative defect below $1/4$. Hence the complete target box
  of radius $2^{-96}$ is covered. The guard sizes exceed $2^{-18}$
  and the spacing parameters, when used, are positive.
* [The second calculation](seventh_drop_reverse.py) starts from
  the integer inputs again, using the shifted-block six-product
  chart and the two genuine polar products in the other budgets.
  It uses 320-bit real balls, five midpoint steps and its own
  center constants. The radius is $2^{-80}$. The preconditioner
  norm is below $2^{30}$, the center step below one quarter of
  the radius and the derivative defect below $1/4$ throughout
  the range in (4). Thus the same contraction proof works for
  (4). The constants in the two proofs need not coincide.

[Combined replay](seventh-drop-replay.txt). Both checks use
assertions. The first needs only standard Python, the second
also python-flint. Neither uses data from tracking an inverse
outside the certified boxes.
