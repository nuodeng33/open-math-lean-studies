# Transverse folds of the seven- and eight-product maps

Use the centered monic real charts, zero-based indices and equations
(2)–(6) of [the cubic-line theorem](CUBIC-LINE.md). Let $\pi$ be
the projection in (5) from the eight-product parameter space to the
seven-product parameter space. Write $\sigma$ for its section with
$J=0$ and $D=dT$, so $Y_8=T Y_7$.

**Theorem.** Both maps can have a fold in the cubic coefficient at a
common choice of the first six products. More precisely, the two
hypersurfaces
$$
 \det D\Phi_7(\pi x)=0,\qquad \det D\Phi_8(x)=0
$$
meet transversely at a real point with $\kappa>3$. At that point the
seven-product branch has a strict minimum of the cubic coefficient
and the eight-product branch has a strict maximum, each with all its
other output coefficients held fixed. All four pairs of determinant
signs occur arbitrarily close to this point.

Consequently the regularity of either member of the pair cannot be
inferred from the other, even away from the boundary $\kappa=0$.
The two critical neighborhoods fail on opposite sides. **Both of
these exact targets nonetheless have other real regular preimages**,
with different third and fourth product spaces, as shown in §4.

## 1. Two parameters and the targets they trace

Let $y_*$ be the certified seven-product parameter over $X^{44}+X^3$.
Use $e_i$ for coordinate vectors in the relevant parameter space. Set
$$
 y(a)=y_*+a e_{33},\qquad
 x(a,b)=\sigma(y(a))+b(e_{42}+e_{43}).
$$
Here $a,b$ are line parameters, separate from the coefficients in (3).
In (3) the first change adds $aQ$ to $G_0$. In (4) the second sets
$J=b(X+S)$. For all $a,b$, both $\pi x(a,b)=y(a)$ and the six-product
projection of $y(a)$ in (6) is constant. In fact $T,M,N,R,K,\kappa$
are all fixed. The two outputs are
$$
 \begin{aligned}
 Y_7(a)&=X^{44}+X^3+aQ(F_0+f),\\
 Y_8(a,b)&=Y_7(a)\bigl(T+b(X+S)\bigr).
 \end{aligned}
$$
Indeed $d$ in (5) is the constant of $Y_7(a)$, here zero. In
particular the cubic coefficients are exactly 1 and 0, respectively.

The [interval check](cubic_folds.py) gives the following points.
The decimals identifying the line parameters are rounded. The
[replay](cubic-folds-replay.txt) contains the enclosures.

| $a$ | $b$ | Seven-product map | Eight-product map |
| ---: | ---: | --- | --- |
| 0 | 0 | regular | regular |
| 0 | 0.8026419357764874 | regular | minimum |
| 0.7797183519731136 | 0 | minimum | regular |
| 0.7797183519731136 | 0.5845729551906273 | minimum | maximum |

The last two rows use exactly the same $a=a_*$. Write $b_*$ for the
last entry in the second column. At this double fold, add a small
nonzero number $s$ to the cubic coefficient of **each** target,
leaving all the other coefficients of each fixed. For $s>0$ the
seven-product fold has two nearby real solutions and the eight-product
fold has none. For $s<0$ the roles are reversed. Thus even if the two
programs are allowed to vary independently, they cannot both realize
these perturbed targets in the specified neighborhoods. This assertion
does not concern preimages outside the neighborhoods.

## 2. The differential test and its interpretation

At a putative fold let $P=D\Phi_m$ and let $C$ be the submatrix
obtained by deleting output row 3 and input column 23. The latter
is the squared spacing $\kappa$. The calculation encloses $\det C$
strictly above zero. Set $v_{23}=1$ and $c_3=1$, with $v$ a column
and $c$ a row. Solve the remaining linear systems
$$
 (Pv)_i=0\quad(i\ne3),\qquad (cP)_j=0\quad(j\ne23).
$$
These choices are smooth wherever $C$ is invertible. At a zero of
$\det P$, they span the right and left kernels.

For a line in direction $u$ the two numbers checked are
$$
 B_*=c D^2\Phi_m[v,v],\qquad A_*=c D^2\Phi_m[u,v].
$$
Fixing every output except row 3 leaves a smooth local curve with
coordinate $\kappa$ and tangent $v$. At a zero of the determinant
the free output has first derivative zero and second derivative
$B_*$. To see the latter, differentiate along the curve twice and
multiply by $c$, using $cP=0$ and $c_3=1$. Hence $B_*>0$ gives
a minimum and $B_*<0$ a maximum, with the two local inverse points
on the indicated side. Along the input line, the derivative of
$\det P$ at a zero equals $(-1)^{3+23}\det(C)A_*$ by the cofactor
formula. Thus a nonzero $A_*$ proves transversality on that line.

| Fold | Direction $u$ | Bounds on $B_*$ | Bounds on $A_*$ |
| --- | --- | ---: | ---: |
| Eight at $a=0$ | $e_{42}+e_{43}$ | $(0.015,0.016)$ | $(-0.073,-0.072)$ |
| Seven at $a_*$ | $e_{33}$ | $(0.426,0.427)$ | $(-8.45,-8.44)$ |
| Eight at $(a_*,b_*)$ | $e_{42}+e_{43}$ | $(-0.094,-0.092)$ | $(-0.116,-0.115)$ |

On the surface $x(a,b)$ the first determinant in the theorem is
independent of $b$. Its derivative in $a$ and the derivative of
the second determinant in $b$ are both nonzero at $(a_*,b_*)$.
The two-by-two differential is triangular and invertible. The inverse
function theorem proves the transverse intersection and the assertion
about signs.

## 3. Certification

Run with assertions enabled and python-flint installed.

```sh
python -B cubic_folds.py --joint --fold
```

The [reverse evaluator](seven_cubic_reverse.py) computes both
products $P_\pm$ and all derivative polynomials. It returns the
coefficient residual against the cubic target and its Jacobian.
The calculation uses 320-bit Arb arithmetic. To enclose the exact
seven-product base point it takes four Newton proposals from the
printed integer seed in units of $10^{-17}$. On the box of radius
$2^{-190}$ around the resulting point the fixed inverse at the center
gives a derivative defect below $1/2$ in maximum row sum and a center
correction below half the radius. This is a contraction into the box.
The separate joint rank tests use radius $2^{-70}$ and check the
determinants at both cubic lifts, the projection of the eight-product
lift and the extension of the seven-product lift.

For each line the code starts with endpoints 0 and 1 with opposite
determinant signs. It bisects 85 times for the first eight-product
fold, 115 times for the seven-product fold and 65 times for the
last eight-product fold. Each sign is certified on the entire
inherited box. In particular the last calculation uses the interval
for the critical seven-product input. Existence follows by continuity.
On the resulting closed intervals the minor and both derivatives
pass the stated tests. Each zero in the bracket is simple and has
the same crossing sign, so the selected zero is unique there.

The second derivatives use polynomial interpolation. For fixed
$c,v,z,u$ set $f(s)=c D\Phi_m(z+su)v$. By (2), $A,B$ have
parameter degrees at most 5 and 4. Hence the two factors in $Z$ have
degrees at most 5 and 4, $Z$ has degree at most 9 and (4) has degree
at most 11. The same bound holds for (3). Consequently $f$ has degree
at most 10, even though the evaluator uses square roots. For
$h=2^{-10}$ differentiating the Lagrange formula on $-5h,\ldots,5h$
gives the exact identity
$$
 f'(0)=\frac{1}{h\binom{10}{5}}
 \sum_{j=1}^5\frac{(-1)^{j+1}}{j}\binom{10}{5+j}
 \bigl(f(jh)-f(-jh)\bigr).
$$
All calls check $\kappa>0$, including at these interpolation nodes.
There is no discretization error in the derivative.

For use in further interval calculations, `fold(deep=True)` returns
parameter boxes at 560-bit precision with a starting radius of
$2^{-360}$ and 200, 270, 180 bisections, respectively. The keys
`base7`, `single8`, `fold7`, `lift8_from_fold7`, `double8`
refer to $y_*$, the first eight-product fold, $y(a_*)$,
$\sigma(y(a_*))$ and $x(a_*,b_*)$.

## 4. Both local failures are compensated at the same two targets

Let $p=Y_7(a_*)$ and $q=Y_8(a_*,b_*)$ from §1. Both have
preimages in their respective charts with
$$
             L_2>0,\qquad H_6<0,\qquad \kappa>1/64 .
$$
At the original critical preimages the first two signs are reversed.
The coefficient $H_6$ is intrinsic to the third space since a monic
octic there is unique modulo degree four. Thus the new solutions
really use different prefixes, even allowing a basis change within
the old spaces. The alternatives for the two targets are chosen
independently.

There is also an incompatibility with the other target even if
its inverse is allowed to change. Within (3) and (4), common
four-product spaces force
$$
 p_{42}=4H_6+3L_2,\qquad q_{54}=5H_6+4L_2,\qquad
 H_6=4p_{42}-3q_{54},\quad L_2=4q_{54}-5p_{42}.
$$
The first two identities follow from the second drops of
$H^4L^3,H^5L^4$. At these two targets the right sides give
$H_6>1/4$ and $L_2<-1/2$, verified by the original parameter
enclosures. They keep these signs under independent changes
of the two targets by at most $2^{-94}$ in maximum norm. Either
alternative inverse below therefore rules out sharing the four
products with **any** inverse of the other target in these same
charts. This says nothing about other eight-product histories.

In fact **every** centered monic target within coefficient maximum
distance $2^{-94}$ of $p$ or of $q$, in its own degree, has a
regular inverse with these alternative signs. This includes both
signs of the synchronized perturbation for small nonzero $s$.
The linked double fold cannot certify a common gap even at the
level of these two particular charts.

Run `python -B cubic_other.py` with assertions enabled. The
[script](cubic_other.py) uses the deep enclosures above for both
critical parameter vectors. Evaluating them as intervals gives the
actual target boxes. The printed integer proposals for the new
inverses are in units of $10^{-17}$. At each of the new centers
the script takes the midpoint of an inverse enclosure as a fixed
real matrix. It verifies maximum row norm below $2^{28}$, center
correction below $2^{-110}$ including all uncertainty in the **target**,
and derivative defect below $1/4$ on a closed box of radius
$2^{-65}$. For a target change bounded by $2^{-94}$ one has
$$
           2^{-110}+2^{28}2^{-94}+2^{-65}/4<2^{-65}.
$$
This proves contraction and invertibility as in the cubic-line proof.
[Reproduction log](cubic-other-replay.txt). The argument is local
in target space. It supplies no uniform coverage statement over
other critical values.
