# Finite endpoints at zero spacing in the seven-product problem

Use the real polar coordinates of [the winding certificate](SEVEN-CIRCLE.md).
Keep the parameter names and ordering of that note. Allow $\kappa=0$
temporarily in the polynomial identities and call the resulting level
the spacing boundary. The positive side $\kappa>0$ is the surface
under investigation. Zero spacing by itself does not supply two
distinct real product positions.

For every general $Y$, **escape with all the entries except $N,K$
bounded can be completely described on the quotient**. Along a
semialgebraic escaping arc of this kind one can exchange the two inputs
of one product if needed, once on the tail, to make every entry
bounded. The limiting spacing is zero, with $N\ne0$ and $(a,b)\ne0$.
For each of the eight rays of the winding certificate there are only
finitely many possible such endpoints, computed from two square
polynomial systems. An unbounded entry from the remaining list is
still possible. The criterion below does not assume compactness.

## 1. Which scale changes are only input exchanges

The 45 parameters are the eight prefix entries, $M-T,R-H,N,K$
of lengths $4,3,4,4$, the spacing square $\kappa$, $\beta$, the
three six-vectors $f,g,W$ and $a,b$. Write $t=\sqrt\kappa$. The
two operands at each sign have mean $M\pm tR$ and half-difference
$N\pm tK$. Reversing the sign of $N-tK$ acts by
$$
                      (N,K)\longmapsto(tK,N/t).                   \tag{1}
$$
Simultaneous exchange instead negates both. The other 37 entries
are unchanged. We use boundedness of these entries, including the
three lists of readout coefficients.

Suppose an arc going to an end has these 37 entries bounded.
The two monic factors $F,G$ stay bounded in coefficient norm.
Indeed $FG=Y-W$ is a bounded family of monic polynomials, so all
its complex roots are bounded and this also bounds the two monic
factors. The formula for $G$ now bounds $NK$ and that for $F$
bounds $N^2+t^2 K^2$. Hence $N,tK$ are bounded, by evaluation at
nine distinct real numbers followed by interpolation. Also
$\|N\|\|K\|$ stays bounded because multiplication on the two unit
spheres of real polynomials of degree at most eight has a positive
minimum norm. The coordinates in $(H,X^4,X^2,X)$ are controlled by
the coefficients, since the monic pivot and the low basis permit
triangular recovery. If $t$ stays away from zero the entire arc
is bounded away from any loss of positivity and cannot escape.
Thus $t\to0$ on an escaping semialgebraic arc.

Both $N$ and $tK$ cannot tend to zero together over general $Y$.
If they did, the first polar expression would limit to
$M^2+aHX$. A subsequential limit of $NK$ is still a product of two
members of $\langle H,X^4,X^2,X\rangle$, or zero. This follows by
rescaling the two factors inversely and using boundedness of the
product of their norms. Modulo the old space $V$ all such products
belong to the span of
$$
                    H^2,\ HX^2,\ HX,\ LX^2,\ LX,\ X^3 .
$$
This containment follows by expansion even at $h=0$. The $bHX$
term is in the same span. Absorb all old-space changes in $f,g$.
The limiting outputs therefore use at most
$$
           8+4+3+1+18+1+6=41
$$
parameters for the prefix, the two means, $\beta$, the three
readouts, $a$ and the remaining product class. This cannot be
dominant in the 43-dimensional target. In particular the exception
is independent of the arc. This count also excludes $N=0$ on
the finite spacing boundary.

The product of the norms of $N,tK$ tends to zero. Exactly one
of the two now has nonzero limit. By (1) put it in the $N$ slot.
Then $K$ is bounded by the $NK$ estimate. The full coordinates
converge on the chosen semialgebraic tail. The limit is unique
up to simultaneous exchange among the bounded orderings, since
the other two orderings have an unbounded $K$. The condition
$\kappa=a=b=0$ has source dimension 42 and is absent for general $Y$.
Also $h\ne0$ at the limit by [the weak product bound](MARKED-CURVE.md#1-the-surface-and-two-charts-of-the-curve).
All of this holds without a no-program assumption.

## 2. The two boundary systems and local continuation

Use the full equations for $(F,G,Y)$ and impose either of
$$
             \mathcal A_0:\quad\kappa=a=0,\qquad
             \mathcal B_0:\quad\kappa=b=0 .
$$
Both are maps from affine 43-space to the 43 coefficients of $Y$.
Each is dominant and hence has finite regular fibers over general
targets. The signs in the following table are independently
attainable on real open sets, including under the restriction
$U>0,\ hh_*<0$ of [SEVEN-ENDS §3](SEVEN-ENDS.md#3-a-sign-region-fixed-by-the-target).

| $h$ | Other correction | $\mathcal A_0$ seed and determinant | $\mathcal B_0$ seed and determinant |
| ---: | ---: | ---: | ---: |
| $-$ | $+$ | 1, 53034 | 1, 18951 |
| $-$ | $-$ | 8, 64849 | 8, 13993 |
| $+$ | $+$ | 15, 51576 | 15, 49489 |
| $+$ | $-$ | 39, 22331 | 24, 48701 |

In the [integer computation](seven_spacing.py), for each coordinate
replace the state $s$ by $48271s\bmod2147483647$ and use
$(s\bmod7)-3$. Set the two required entries to zero. Increasing
order of remaining inputs and of output coefficients fixes the
determinant sign. The table reduces the exact integral determinants
modulo 65537. The script differentiates each row independently by
degree-nine integer interpolation. See the [replay](seven-spacing-replay.txt).
These eight witnesses have separate targets. The tests do not
imply that all signs occur at the same target.

At an $\mathcal A_0$ endpoint, $\kappa,a$ are local coordinates
on the extended surface by the inverse function theorem. Here $b$
has strict sign. The local ray equations are
$$
            a=0,\qquad a+2t\,b(t^2,a)=0,\qquad
            a-2t\,b(t^2,a)=0 .
$$
On $t>0$ there are exactly three arcs at this endpoint, each unique
for small $t$, with initial $a$ slopes $0,-2b(0,0),2b(0,0)$.
At a $\mathcal B_0$ endpoint use $\kappa,b$ instead. Here $a$ has
strict sign, so only $b=0$ arrives and has one local arc. These
claims are for the four lines in the rescaled correction plane
$(a,2tb)$ and their eight open rays.

## 3. A finite alternative on any hypothetical miss

Use the eight continued ray curves on the quotient issued from one
of the certified ends. The same construction works on either residue
sign. The exact single crossing on each ray survives the quotient,
since every translated copy of the certified circle projects
one-to-one to the same circle. Without a genuine program these eight
curves go to other ends, by [the cylinder argument](SEVEN-CIRCLE.md#5-an-end-for-every-target-and-a-necessary-compensation).

If the 37 entries stay bounded on all eight opposite tails, their
endpoints must include at least four different classes up to
simultaneous exchange. There must be points in $\mathcal A_0$
with $b>0$ and with $b<0$, and points in $\mathcal B_0$ with
$a>0$ and with $a<0$. The first two kinds can each receive three
rays and the other two one each. This conclusion is **necessary**,
without requiring that three rays with the same possible limit
actually reach a common point. The limiting points have the same
sign of $h$ as the initial circle. On the side $hh_*<0$ they
also satisfy $U>0$ and the strict product bound of SEVEN-ENDS,
since $h\ne0$ at every such finite limit.

Thus if even one of the four finite tests fails on the required side
and there is no genuine solution, some specified ray continues to a
tail with at least one of the 37 exchange-invariant coordinates
unbounded. An apparent divergence confined to $N,K$ cannot account
for this alternative.
