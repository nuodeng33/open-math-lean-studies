# Typical minimum costs at 32, 44 and 56

We use the [real same-degree model](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-25/README.md).
An open gap always refers to the union over **all** real programs.
[The accompanying transfer theorem](AFFINE-GAPS.md) tests three related
quotient maps against this definition. A stronger
[whole-fiber test](QUOTIENT-PLANES.md) at 32 and 44 allows a completely
arbitrary remainder after the lower target has been fixed.
A [single explicit divisor](UNIVERSAL-DIVISOR.md) gives a compatible
comparison at all three budgets with the quantifiers in its §1.
[Translation on every source orbit](ORBIT-FIBERS.md) works for all
fixed divisors, both directions and every real input. [The selected
upper inverses](ODD-PREFIX-SEPARATION.md) separate from all general
lower prefixes even for an expanding ball of remainders.
[Simultaneous division](QUOTIENT-TOWER.md) determines how much
algebraic inverse information is shared by fixed quotients.
[Real separation for lists](REAL-QUOTIENTS.md) treats actual costs and
cuts among such queries, conditional only on a gap at the chosen degree.
[All active affine projections](ALL-LINES.md) have global real
sections by regular programs. The [octic and sextic exterior](OCTIC-EDGE.md)
at 44 confines escaping low exceptions to one plane of directions.
[Nonlinear projection](NONLINEAR-PROJECTION.md)
gives separate algebraic and finite-wall results.
[Rigidity of octic readouts](READOUT-TRANSFER.md) excludes nonlinear
dominant transfers preserving that direction with just the twelve new
coordinates, even with branch changes. It also describes the collapse
of the low image for a uniform rational descent.
[Signed cuts of the marking curve](MARK-CUTS-44.md) test all genuine
seven-gate inverses, including pairs on a single component.

The [worst-error formulation](WORST-ERROR.md) retains real limits and
locates [balanced nearest contacts](WORST-CONTACT.md) in a positive gap.
The [prefix comparison](PREFIX-GAME.md) proves a strict decision-order
inequality within each of four individual histories.

## 1. The two ends of the typical set

Write $\Pi_r=\mathbb R[X]_{\le r}$ and
$\mathcal X_r=\{P\in\Pi_r:[X^r]P\ne0\}$ for $r\ge1$.
For $P\in\mathcal X_r$ let $c(P)$ be the **minimum** number of nonscalar
products evaluating it exactly, starting from $1,X$ with free real linear
combinations. Define, in the relative Euclidean topology of $\mathcal X_r$,
$$
 E_{m,r}=\{P:c(P)\le m\},\qquad
 H_{m,r}=\mathcal X_r\setminus\overline{E_{m,r}},\qquad
 T_r=\{j:\operatorname{int}\{P:c(P)=j\}\ne\varnothing\}.
$$
Thus a typical cost is a value of the minimum cost on a nonempty open
set. Padding a program with products does not give another typical cost.

**Proposition.** The set $T_r$ is finite and nonempty. Its endpoints satisfy
$$
 \begin{aligned}
 \min T_r&=\min\{m:\operatorname{int}E_{m,r}\ne\varnothing\},\\
 \tau(r):=\max T_r&=\min\{m:H_{m,r}=\varnothing\},\\
 d(m)&=\max\{r:\tau(r)\le m\}.
 \end{aligned}                                                     \tag{1}
$$
In particular $\tau(r)$ is the least budget for which a dense open
set of degree-$r$ targets is **exactly** evaluable.

**Proof.** A scalar program template takes each new product of two
arbitrary real linear combinations of the available registers, then
takes a linear readout. Redundant gates can be padded with zero.
All coefficients through $2^m$ are polynomial functions of finitely
many real parameters. Match coefficients, imposing every zero above
$r$ as well. For $r>2^m$ the output set is empty. Projection makes
$E_{m,r}$ semialgebraic by Tarski–Seidenberg. This places no bound on
the parameters and permits intermediate degrees above the target.

Horner gives $c\le r-1$. Thus the strata
$E_{j,r}\setminus E_{j-1,r}$, with $E_{-1,r}=\varnothing$, form a finite
semialgebraic partition. The union of their interiors is dense open.
For instance, take sign descriptions of the strata and remove the
zero sets of all nonzero polynomials used in the descriptions. Membership
is then locally constant. This proves the first formula. The same
argument shows that a stratum with index $>m$ has interior for some
such index precisely when $H_{m,r}$ is nonempty. In one direction
its open patch is disjoint from $E_{m,r}$ and hence from its closure.
In the other direction intersect $H_{m,r}$ with the dense union.
This proves the second formula and the dense-open assertion. The
third follows by maximizing over the exact degree, which is bounded
by $2^m$. $\square$

The first formula also gives the least budget with no nonzero
rational coefficient relation on $E_{m,r}$. Indeed the defining
sign descriptions can be taken over $\mathbb Q$ by elimination, so
an empty interior forces the product of the nonzero defining polynomials
to vanish throughout the set. Conversely a polynomial vanishing on an
open set is zero. No closure in an ambient higher-degree output set
was used. In particular (1) does not infer density at degree $r$ from
a larger attainable degree at the same budget.

## 2. All possible typical values at the three degrees

Let $r_m=12m-40$ for $m=6,7,8$. Write $H_m=H_{m,r_m}$,
$E_m=E_{m,r_m}$ and $\varepsilon_m=\mathbf1_{\{H_m\ne\varnothing\}}$.

| $m$ | $r_m$ | Exact cost everywhere at most | $\min T_{r_m}$ | $\max T_{r_m}$ |
|---:|---:|---:|---:|---:|
| 6 | 32 | 7 | 6 | $6+\varepsilon_6$ |
| 7 | 44 | 8 | 7 | $7+\varepsilon_7$ |
| 8 | 56 | 9 | 8 | $8+\varepsilon_8$ |

Here are the independent inputs and how they enter.

* The [degree recurrence and witnesses](SYNTHESIS.md) give algebraic
  maxima $20,32,44,56$ at budgets 5 through 8. In particular $E_{m-1,r_m}$
  has empty interior and has nowhere dense closure. At each $r_m$,
  [the cubic charts](CUBIC-LINE.md) give a regular real inverse at
  $X^{r_m}+X^3$. The leading and next coefficients are restored by
  output scaling and input translation. This supplies interior at
  cost at most $m$, and removing $\overline{E_{m-1,r_m}}$ gives an
  open set of cost exactly $m$.
* At 32 and 44 write $Y=X^2 Q+aX+b$. The exact degrees of $Q$ are
  [30](../README.md) and [42](SEVEN-42.md), respectively. Use the
  all-target constructions with six and seven products. The square
  is available since the first non-affine register is a quadratic
  with nonzero leading coefficient. One more product suffices.
  At 56 write $Y=XQ+b$ and use [55](EIGHT-55.md) with eight
  products, then multiply by $X$. These arguments use the
  specified exact degrees only. An alternative at all three
  budgets is to realize a large cubic shift by the cubic-line
  theorem and correct by the one additional product $X^2 X$.

It follows that $T_{r_m}$ is $\{m\}$ or $\{m,m+1\}$ with the second
case exactly when $\varepsilon_m=1$. In fact
$$
             H_m=\operatorname{int}\{Y:c(Y)=m+1\}.                 \tag{2}
$$
At 44 the [finite fold theorem](TERMINAL-MONODROMY-44.md) shows
what extra test would turn a real fold into a genuine open gap.
[Joint inverse independence](TRANSLATED-QUERIES-44.md) concerns
algebraic choices only.

An exceptional target of cost $m+1$ alone would not settle this bit.
A typical cost of $m$ is also compatible with a nonempty $H_m$.

## 3. The exact logical content of local convexity

The [one-hole construction](TWO-HOLES.md) gives $d(5)=20$ with
the upper bound above. The [omission of 31](../README.md) and the
[seven-product exclusion at 43](SEVEN-FLAG.md), together with the
three lower constructions and the algebraic maxima, give
$$
 (d(5),d(6),d(7),d(8))
       =(20,32-2\varepsilon_6,44-2\varepsilon_7,56-\varepsilon_8).
                                                                    \tag{3}
$$
The bit records an extra typical cost. Its multiplier in (3) is a
degree loss, different at eight products.

| Claim | Equivalent bit inequality | Required open-gap implication |
|---|---|---|
| $2d(6)\le20+d(7)$ | $2\varepsilon_6\ge\varepsilon_7$ | $H_7\ne\varnothing\Rightarrow H_6\ne\varnothing$ |
| $2d(7)\le d(6)+d(8)$ | $4\varepsilon_7\ge2\varepsilon_6+\varepsilon_8$ | $(H_6\ne\varnothing\ \lor\ H_8\ne\varnothing)\Rightarrow H_7\ne\varnothing$ |

In the second row the right side of the bit inequality is at most
three, so only $\varepsilon_7=0$ imposes a restriction. Thus the
conjunction is equivalent to
$$
                \varepsilon_6=\varepsilon_7\ge\varepsilon_8.         \tag{4}
$$
The corresponding triples are $(32,44,56),(30,42,56),(30,42,55)$.
In particular propagation of a gap from 44 to 32 would prove the
first inequality. The other two directions together would prove the
second. The existence of a gap at 56 is not required for either.
These are equivalences. We have not established (4).

## Verification and scope

[Input replay](typical-inputs-replay.txt) reruns the finite-budget
recurrence through eight, the separate sieve at seven, the three
monomial certificates and the linked full-rank cubic test.
[The transfer proof](AFFINE-GAPS.md) and its independent
[interval replay](typical-replay.txt) treat arbitrary fixed polynomial
divisors, including the two-step quotient. The proofs here are classical.
The existing [six-product formal result](../../MatrixFormal/MatrixCertificates/Degree32SevenCost.lean)
covers its own cost and open-set assertions.
