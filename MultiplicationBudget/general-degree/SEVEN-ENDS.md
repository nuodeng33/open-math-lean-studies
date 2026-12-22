# Exchange, signs and the number of ends required by a miss at 44

This note concerns a **single** general centered monic degree-44
real target $Y$. Use the ordered real surface $\mathcal S$ of
[SEVEN-CIRCLE](SEVEN-CIRCLE.md), retaining $\kappa>0$.
It has a map to the correction plane $(a,b)$. A zero gives exactly
the genuine polar program. Write $\mathcal Q$ for the quotient
by independently exchanging the two inputs at each of the two
marked products.

**Necessary conditions for a miss.** Suppose $Y$ has no seven-product
program. For **each** sign of the prefix residue $h$ the following hold.

1. The certified circle gives one annular end in $\mathcal Q$ and
   four different annular ends in $\mathcal S$. Every one has
   winding of absolute value one. At the same residue sign the
   four have equal oriented winding.
2. In $\mathcal Q$ the component of this end must contain another
   end of nonzero winding. In $\mathcal S$ the certified ends require
   **at least four additional ends** in their components altogether,
   at least two of them with nonzero winding.
3. The sum of the first Betti numbers of these ordered components
   is at least four. In both the ordered and unordered problems the
   circle is primitive in integral first homology.
4. On one sign side specified in §3 all the necessary compensation
   takes place with two fixed strict inequalities on $u,v$.
   At any bounded limit in the interior of these inequalities there
   must be a further degeneration if all parameters stay bounded.

In particular the ordered surface of any general miss has at least
sixteen ends and first Betti number at least eight. The count of
sixteen is an ordered count. On the quotient we require at least
four ends in total. These are necessary conditions, with no claim
that the real surface is known to violate them.

## 1. The covering

Write $t=\sqrt\kappa$. The means of the two operand pairs are
$M\pm tR$ and the half-differences are $N\pm tK$. The latter
are two vectors of length four. Replacing either of these vectors
by its negative exchanges the two operands of the corresponding
product. The change between $(N,K)$ and the two differences is
invertible for $t>0$. These sign changes fix the prefix, the two
products, $a,b$ and every output coefficient. Each preserves
orientation on the parameter space and on its regular fibers,
since the number of flipped coordinates is four.

A fixed locus of any nontrivial exchange requires one of the
four-vectors to be zero. This costs four parameters on the full
45-dimensional source and its image therefore misses all general
$Y$ in dimension 43. Thus the group $G=(\mathbb Z/2)^2$ acts freely,
and the quotient is an oriented surface. The quotient can be handled
by ordinary finite covering theory, with no added points at zero
spacing. All claims about ends use finite type. For example use a
proper semialgebraic exhaustion on $\mathcal S$ as in SEVEN-CIRCLE,
summed over $G$ to make it invariant. It descends to a proper
exhaustion on $\mathcal Q$.

Consider the certified level circle $C$. Its projection to the
correction plane avoids zero and has winding of absolute value one.
An exchange takes it to another connected component of the same
level or stabilizes the circle. If a nontrivial subgroup stabilized
it, the angle map would factor through a covering of circles of
degree greater than one in absolute value. This contradicts the
winding. Thus its four translates are disjoint. They remain disjoint
on the whole tail and give the four distinct lifts of the quotient
end. The correction map is invariant under the group and all
exchanges preserve orientation, which proves equality of the
four contributions. The quotient circle retains degree of absolute
value one.

This part holds also for a general target with genuine programs.
In particular the four ordered copies do not provide four
different unlabelled solutions.

## 2. Extra ends and an exact signed count

For a general target, each correction zero on the smooth surface
is regular. Indeed the original derivative with $a,b$ fixed at
zero is invertible there by [the square chart](SCALAR-67.md).
Restricting the correction derivative to the surface therefore
gives an isomorphism to the plane. There are only finitely many
such points. The following identity on a connected component of
either surface uses the positive boundary orientation of a compact
core containing all its zeros,
$$
     \sum_{\text{ends }E} \operatorname{wind}_E(a,b)
     = \sum_{\substack{p\text{ on the component}\\a(p)=b(p)=0}}
                       \operatorname{sgn}\det D_p(a,b).
$$
Remove little open discs about the zeros and apply the boundary
relation to the normalized correction map. The inner boundary
circles have the opposite orientations, giving the identity.
It gives a sufficient test for actual attainment if the total
boundary degree is known to be nonzero. It does not count pairs
of zeros of opposite signs.

Under the miss hypothesis the normalized correction map is defined
everywhere. A circle with degree $\pm1$ must give a primitive
nonzero homology class. In particular the quotient component
containing the certified end must have at least one other end of
nonzero winding. Every such additional quotient end has at least
two ordered lifts, as follows.

The monodromy of a boundary circle on a fiber of the four-fold
cover is translation by some element of $G$. If this element is
zero there are four boundary lifts of degree one. If it is nonzero
there are two lifts of degree two. A lift of a nonzero winding
end still has nonzero winding. Consequently two or more additional
quotient ends already give at least four additional ordered ends.
If there is exactly **one** additional end its monodromy is zero.
Indeed the sum of all boundary classes vanishes in first homology
of the quotient core. Monodromy factors through that homology since
$G$ is abelian, and the certified boundary has trivial monodromy.
The single other end therefore gives four lifts too.

There are at most four ordered components above this quotient
component. Each has at least one of the four certified ends. For
a connected oriented surface with $b$ ends the oriented circles in
a compact core supply $b-1$ independent first homology classes.
Summing over the ordered components gives at least $8-4=4$ on
this residue sign. The two signs cannot communicate over a general
target by the weak rank drop at $h=0$. This proves the counts.

## 3. A sign region fixed by the target

Put $\alpha=Y_{42}$, $\gamma=Y_{41}$ and
$\chi=Y_{39}-\alpha\gamma$. The three head equations of
[SEVEN-CIRCLE §1](SEVEN-CIRCLE.md#1-the-surface-and-its-distinguished-curves)
give
$$
 \begin{aligned}
 U&=u-2d=(11u-2\alpha)/3,\qquad V_1=v-2e=(11v-2\gamma)/3,\\
 h&=\tfrac7{11} UV_1+h_*,\qquad
 h_*=\frac{\alpha\gamma+11\chi}{44}.
 \end{aligned}
$$
For general $Y$ we have $h_*\ne0$. Choose the certified end with
$h$ opposite to $h_*$. On this entire connected component
$$
 U>0,\qquad
 \operatorname{sgn} V_1=-\operatorname{sgn}h_*,\qquad
 U|V_1|>\tfrac{11}7|h_*|.
$$
Indeed the product cannot vanish and $u$ tends to positive infinity
on this end. These conditions hold in the quotient and on every
ordered lift. They apply in particular on every compensating end
of this component and on all eight disjoint ray curves of
[the crossing calculation](SEVEN-CIRCLE.md#4-certified-crossings-of-four-real-conditions).

There is a more precise escape alternative. Along the other end
of any one of those ray curves either some parameter is unbounded
or $\kappa$ tends to zero. In fact these curves are semialgebraic
and admit one-sided limits in the extended reals. If all parameters
stay bounded and $\kappa$ stays bounded below, the limit solves
the same equations in the surface. A loss of $h$ is impossible
there over a general target. This contradicts escape. If $U$ tends
to zero the sign inequality already forces $|V_1|\to\infty$.
These restrictions do not exclude an annular end at the spacing
boundary or at unbounded parameters.
