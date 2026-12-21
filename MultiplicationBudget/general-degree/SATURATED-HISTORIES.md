# From a saturated pivot history to a real rational chart

Use the [pivot-degree model](BELLMAN.md). Fix **one history** of positive factor
degrees and distinct newly added pivots $(a_i,b_i,z_i)$, including
their order. The output has exact degree $r$, a final pivot, with
all higher coefficients zero. Constants are implicit. A reduced
basis of a space includes its constant direction and has a monic
vector at each positive pivot with all other pivot coefficients
zero. Write $V_i$ for this space at cut $i$, and use the same symbol
for the finite list of coefficients in its reduced basis. A price
$q_i$ bounds the transcendence degree of $V_i$ over the field of
$V_{i-1}$ for every actual transition in this history. The prices
may depend on the specified history. At readout put
$q_{m+1}=m+2-\#\{d\in D_m:d>r\}$ and $V_{m+1}=p$, the output
coefficient vector. Let
$$
 Q_j=\sum_{i=1}^j q_i,\qquad \sigma=Q_{m+1}-(r+1).
$$

## 1. An exact budget for failures of saturation

At an independent output define
$$
 \delta_i=q_i-\operatorname{trdeg}_{\mathbf Q(V_{i-1})}V_i,
 \qquad
 \epsilon_i=\operatorname{trdeg}_{\mathbf Q(V_i)}V_{i-1}.
$$
Both integers are nonnegative and
$$
                  \sigma=\sum_{i=1}^{m+1}(\delta_i+\epsilon_i).
                                                               \tag{1}
$$
Indeed compute the transcendence degree of the joint field in
both orders and telescope. In particular all prefixes satisfy
$Q_i-\sigma\le\operatorname{trdeg}_{\mathbf Q}V_i\le Q_i$.
At zero slack every prefix is saturated, every preceding space
is algebraic over the next, and all the reduced spaces together
are algebraic over the output. This need not make the raw weights
algebraic over that output.

## 2. Which transitions allow an exact converse

Call a transition ordinary if $a+b$ is new. All its normalized
factor coordinates below the two monic heads are free, the new
pivot is $a+b$, and no additional equation is needed. At an
ordinary transition allow **any** valid price, including a bound
by the space of products.

For a cancellation use the monic reduction in BELLMAN §1.
Select a single coordinate for each degree of the union $C$.
Process rows in descending order, subtracting old basis multiples
at old pivots. At a degree in $C$ solve its zero equation for the
selected coordinate. It first occurs here with coefficient one.
All other coordinates of the two factors are free at this stage.
Test as rational identities all remaining zero equations above
$z$ at nonpivot degrees. Finally require the residual coefficient
at $z$ to be nonzero as a rational function. Divide by it and do
the remaining basis reductions. Work over the field of the old
reduced space. Discarding constants and normalizing the two heads
is lossless at the level of successive spaces and final readout.

The following two options for a cancellation price suffice.

* When all the remaining zero equations are already identities
  for the generic preceding chart, use **any** valid price.
  For example, if an earlier gate produced the same leading sum
  from this same pair and $z$ equals the maximum possible degree
  $\max(a+b',b+a')$ of the difference, all higher reductions
  vanish identically. There is still a nonvanishing test at $z$.
* Otherwise use the union price $p=2k-c-|C|$, or the refinement
  $q=p-B(u)+h(u)$ with $u<z$ and $B(u)\ge h(u)$ from
  BELLMAN §1, where $h(u)=u-\#(D\cap[1,u])$. For the union
  price alone take $B=h=0$. The $B$ coordinates are called
  low in this proof. They occur only through degree $u$ and
  cannot affect any solved or tested high equation.

An important point is to retain the actual low variables in the
**constructed** chart even when the proof records only the $h$
low coefficient slots. No inverse to the low-coordinate map
is required.

## 3. Zero-slack criterion

**Theorem.** Suppose $\sigma=0$ and the prices obey the options
in §2. Make a rational chart successively by the operations above.
Use independent free variables each time, and independent final
readout coordinates on the reduced pivots at most $r$. Then the
following are equivalent.

1. The history admits a characteristic-zero output with $r+1$
   algebraically independent coefficients.
2. All the specified zero tests are rational identities, every
   required pivot is nonzero as a rational function, and the final
   coefficient Jacobian of this chart has a nonzero maximal minor.
3. The real history has a nonempty Euclidean open image in the
   coefficient space of degree $r$.

**Proof.** Assume the first condition. At an ordinary transition
the chart includes every realization of the new space from the old
space. Inductively suppose the preceding chart has passed all
tests and includes all preceding realizations. The Zariski closure
of its image in reduced spaces is irreducible over $\mathbf Q$,
since the domain is a nonempty open set of an affine space. Its
dimension is at most $Q_{i-1}$ by the prices, as all its generic
points are produced by actual gates. The actual old space at
the independent point has transcendence degree $Q_{i-1}$ by
(1) and is contained in this image. Thus it is generic in the
same closure. More explicitly the two ideals of rational
relations on these reduced coefficients are nested prime ideals
of the same dimension and therefore equal.

At a cancellation in the second option the $p-B$ remaining
non-low coordinates must be algebraically independent over the
actual old space. Otherwise recording them and the $h$ residual
low coefficient slots would save at least one further unit,
contrary to $\delta_i=0$. To see the recording claim, set the
low coordinates to zero in the solved factors. Their restoration
changes the product only in $P_u$. Modulo the old space this
change requires at most $h$ scalars. All remaining high equations
hold at the actual point, so they vanish identically over the
old-space field in the free non-low coordinates. Genericity of
the preceding space transfers these identities to the whole
rational chart. In the first option the same identities hold by
assumption. The leading nonvanishing follows in either case from
the actual realization. The updated chart still includes every
realization, since the solved coordinates are unique given the
other ones. This completes the induction.

The resulting rational family contains the independent point.
Its output coordinates have no rational polynomial relation.
In characteristic zero their differentials are linearly
independent over the rational function field, equivalently some
maximal Jacobian minor is nonzero. This gives condition 2.
Conversely, a nonzero minor and all required nonzero denominators
and pivots hold simultaneously at a real point, since their
product after clearing denominators is a nonzero polynomial.
Include the nonzero leading output coefficient in this list.
The inverse function theorem gives condition 3. Finally a real
open image admits no rational identity, yielding condition 1
by the same field argument as for BELLMAN, with this specific
history imposed. Equivalently choose a real point with independent
coordinates in the open set. This proves the theorem.

## 4. Scope and first failure cases

When no unmatched high equation is present, the same rational
chart and Jacobian test is exact at **any** slack. All realizations
of that history belong to the chart. In particular ordinary edges
and repeats with the maximal new label of the same stored head pair have this
property, provided all new pivots pass the nonvanishing test.

With positive slack, an independent history can lose a dimension
on an equation that is not a rational identity on the tentative
chart. Rejecting such a history without studying the equation is
unjustified. Formula (1) gives a bound on the total number of units
lost to such restrictions and to information forgotten by the
successive spaces. Also, at a cancellation with unmatched equations,
a smaller price obtained by a separate product-space dimension
estimate need not imply independence of the high free coordinates.
Use the second option of §2 or prove the needed independence
separately. Zero slack computed with a cheaper, unrelated price
does not suffice for that inference.

For the repeated-square test $D=(2a,a,h,g,\ldots)$, if the first
product of degree $2a$ used the same two heads, write its two
normalized factors relative to today's basis. Whenever
$2h>\max(z,a+g)$, the two current coordinates on the $h$ pivot
have the same sum and product as the corresponding old coordinates.
The two coordinates are therefore the old pair up to interchange.
This is an exact substitution on a prefix chart retaining actual
factors. It is not an assertion of a rational choice of roots from
the reduced space alone. Either order may be tested, followed by
the actual remaining high equations.
