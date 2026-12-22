# Tangent fields on the two label walls at degrees 44 and 56

Use the active coordinates of [READOUT-RIGIDITY](READOUT-RIGIDITY.md)
with $n=44$ or $56$. At 56 this note concerns history 39. Put
$N=n-5$ and write the $N$ output entries as
$$
      h=(Y_i)_{7\le i\le n-2,\ i\ne8},\qquad
      y=(Y_8,Y_6,Y_5,Y_3).
$$
Here $Y$ denotes the full output at the indicated degree.
The four free entries $0,1,2,4$ are omitted.
Use the collision and single-input hypersurfaces of
[TERMINAL-MONODROMY-44](TERMINAL-MONODROMY-44.md) and
[LABEL-WALLS39](LABEL-WALLS39.md).

## 1. One local test on each wall

For either wall and either degree fix a general smooth point
and let $k$ be the conormal normalized by $k_3=1$. Hold $h$
fixed. Take a field of the form
$$
              V_h=\eta+c\,y_8 e_7,\qquad V_y=A y+b ,               \tag{1}
$$
where $e_7$ is the coordinate vector at row seven and $y_8$
means the first entry of $y$. All parameters are constant during
the test on this slice. If
$$
                     k(h,y)V(h,y)=0                              \tag{2}
$$
for all nearby $y$ on this wall in the slice, then the field in
(1) is a multiple of the dilation field $(n-i)Y_i$ on the slice.
This conclusion identifies all coefficients in (1), even away
from the wall. It concerns a local identity on a wall, without
assuming tangency of any chosen real program away from it.

The dilation field works since the walls are invariant under
weighted scaling. There are $(N-4)+1+20=N+17$ parameters.
On the wall vary $Y_8,Y_6,Y_5$ by $s,s^3,s^7$, keeping all high
entries fixed. The dependent entry $Y_3$ is determined locally
because $k_3\ne0$. Use the first $N+16$ Taylor coefficients in
(2), starting at order zero. Take columns in the following order:

* for $j=8,6,5,3$ take $k_j$ times each of $1,Y_8,Y_6,Y_5,Y_3$,
* next take $k_7Y_8$,
* then take $k_j$ for the entries of $h$ in increasing output index.

Delete the last column. The resulting determinants modulo 65537 are

| Degree | Size | Collision | Single input |
| --- | ---: | ---: | ---: |
| 44 | 55 | 51897 | 38604 |
| 56 | 67 | 15763 | 50495 |

Each determinant proves the lower rank bound on the corresponding
irreducible wall, while dilation gives equality. The distinction
between the last column and the extra $k_7Y_8$ column is relevant
to weight minus one.

## 2. Consequences for polynomial vector fields and projections

A polynomial vector field of weight $-j$ has component $i$ of
weight $n-i-j$. For $j\ge0$ it has the form (1) on every fixed
high slice. Indeed the lightest low variable has weight $n-8$,
twice which exceeds every component weight. Among high rows only
row seven can contain any low variable, and there only $Y_8$
can occur. By §1, a tangent field of negative weight vanishes,
since its affine low part has zero diagonal coefficients.
At weight zero the only fields are constant multiples of dilation,
since the diagonal coefficients are constant by homogeneity.
These are identities on the ambient space. The projection of the
wall onto the high entries is dominant by $k_3\ne0$.

In particular every rational map of the active target to a
lower-dimensional affine space, regular and of full differential
rank at the monomial, restricts dominantly to each of the two
label walls. Indeed both walls contain the monomial by scaling.
If such a restriction were not dominant, the kernel of the
differential would be tangent to the general point of that wall.
Using an invertible minor at the monomial, take a rational field in
the kernel nonzero there and clear denominators by a polynomial
nonzero there. The resulting field is tangent to the wall.
Every homogeneous part is tangent separately by homogeneity of
the wall equation. Some part of negative weight has a nonzero
constant coordinate, contradicting the preceding calculation.

Consequently, whenever the finite fold is dominant over this
same base as well, the full geometric group $D_8\wr S_m$ persists
over the algebraic closure of the base field. Indeed all three
indicated inertia generators at the given degree belong to the
geometric subgroup up to conjugacy, by triviality of their
valuations on the base field. Their normal closures generate
the full group by the cited monodromy results. The [full projection result](NONLINEAR-PROJECTION.md) also gives this conclusion
for the weight bound there. The argument uses the geometric subgroup in the compositum with the full
target field. It does not assume that the base alone is
relatively algebraically closed in the target.

## 3. Reproduction

Run [label_tangency.py](label_tangency.py) with NumPy, python-flint
and assertions enabled. See [the replay](label-tangency-replay.txt).
Use the two normalized charts in [LABEL-WALLS39 §1](LABEL-WALLS39.md)
with coordinate 23 set to zero. For 44 stop after $Y=FG+w$,
using only $w=z_{37}T+z_{38}H$. The normalized octic and twelve
of [CRITICAL-39 §1](CRITICAL-39.md) are used for both degrees.
They give the same 44 walls on the general prefix as the
unreduced basis. In the single-input chart at the boundary,
changing the $X$ coefficient of $K$ adds only a multiple of
$X^2$ to the first marked product. This is absorbed in the old
shifts, so the normalization of its three other entries gives
the same wall. Use the first $N$ entries of the seed $a$ of
CRITICAL-39.

Write the wall map as $P(z)/q(z)$ on the $N-1$ free source
coordinates. Here $q=1$ for the collision and $q=2z_{22}$ for
the single input. Solve $P-qY=0$ in rows other than 3 by
successive power-series substitution. The constant derivative
minor is invertible at each sample. At each order the omitted
equation then determines the new coefficient of $Y_3$ using
the constant denominator. Along the resulting series compute the
derivative of $P-qY$ in $z$ with $Y$ held fixed, and solve its
left-kernel equation with $k_3=1$. Scaling this derivative by
the invertible denominator leaves the conormal unchanged.
All required coefficients are rational functions of the initial
chart point. The modular nonvanishings therefore give genuine
characteristic-zero open conditions. The argument applies on
each wall itself since the parameter chart has its dimension
and is dominant onto it.

The implementation packs $s$ as $X^{64}$. Each polynomial
degree before packing is at most 56. To obtain the derivative
through order $m-1$ perturb one parameter by $s^{2m}$,
subtract the nominal residual and use blocks $2m$ through
$3m-1$. Higher powers of the perturbation cannot affect those
blocks. All matrix-vector products are reduced modulo the
prime, and the longest convolution before reduction has
fewer than $68^2$ products of residues, within signed 64-bit
range. Both the original equations and the conormal equations
are checked coefficient by coefficient.
