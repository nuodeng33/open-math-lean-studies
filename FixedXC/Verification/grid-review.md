# Source review of the paraboloid grid and projection results

**AI-assisted mathematical review, 27 December 2026. No human peer review is claimed.** I read the `Grid*` and `SpatialWeakGrid*` modules, `SpatialWeakRectangle`, `Questions` and relevant definitions and proof steps in their imports. I did not compile Lean or replay the kernel. I found no mathematical gap in the reviewed claims under their stated hypotheses.

## Grid and extension size

Let $P_N$ be the hull of $(x,y,x^2+y^2)$ for integers $0\le x,y<N$. The tangent slack is squared distance in the first two coordinates. It strictly exposes each sample, giving exactly $N^2$ vertices. The four samples over $(0,0),(1,0),(0,1),(2,0)$ span affine dimension three for $N\ge3$.

For $N=2^k$ and $k\ge1$, the results give $2k\le\operatorname{xc}(P_N)\le4k$. At $k=1$ the grid lies in $z=x+y$. The full-dimensional statement starts at $k=2$. The singleton $k=0$ is outside the separation theorem.

- **Lower bound.** Choose any preimage of each exposed point. Equal active sets would allow a small feasible step from one lift away from the other, violating strict minimality after projection. A bounded extension with $m$ inequalities has at most $m$ relative facets and hence at most $2^m$ active sets. Thus $4^k\le2^m$.
- **Upper bound.** For $h=N-1$ and $f(i)=a+bi+ci^2$, the difference $f(i)-f(h-i)=(2i-h)(b+ch)$ fixes one quadratic branch for the folded minimum on the lower half. Two common nonnegative generators recover the difference, including at a fixed midpoint. With the two-point base this gives width $2k$ per axis. A valid test $a+X(x)+Y(y)$ splits into $X-\min X$ and $a+\min X+Y$. The full Cartesian grid guarantees both are nonnegative. Joining the dictionaries and balancing the rows yields a bounded exact lift. The $4k$ figure is an upper budget, with no claim of optimality.

The interval recurrence is correctly associated with [Bogomolov, Fiorini, Maksimenko and Pashkovich, Lemma 1](https://arxiv.org/pdf/1401.8138#page=3), building on [Kaibel and Pashkovich’s reflection relations](https://arxiv.org/abs/1011.3597). An independent geometric check takes the product of two interval-parabola extensions and composes their projections with $(x,s,y,t)\mapsto(x,y,s+t)$. Its image is exactly $P_N$.

## What the chart bound measures

Each endpoint chart uses one ordered list of signed four-coordinate rows for **all** globally valid affine tests restricted to that list. Coefficients may vary by test. Endpoints are fixed before the test is chosen. Different charts may reorder, repeat and overlap rows. The constant and shifted coordinate tests recover the true homogeneous matrix by right multiplication. Every relevant determinant scales by the same scalar, with singular maps giving zero determinants.

For one endpoint at most $3N$ first hits occur along each axis. Outside the resulting union for both endpoints, intermediate grid points along both axes force the vertical coefficient of each nonnegative endpoint summand vanishing at that sample to be nonpositive. The tangent has vertical coefficient one. The same witnesses give full row span, justifying the use of endpoint splitting. Hence each chart has at most $12N$ distinct samples, and a cover needs $t\ge N/12$. Conversely $N$ planar lines give weak charts. This obstruction concerns the specified row-cover model. It gives no corresponding lower bound on unrestricted lifts or additive rectangle decompositions.

## Rectangles and uniform projections

`rectangle_extension` requires an exact entrywise sum of nonnegative pieces and a residual of known width. Either orientation is allowed per piece. Zero padding, transposition and concatenation justify adding the costs. Overlapping supports alone do not guarantee the required equality.

`sublinear_projection` fixes $d\in\mathbb N$ and $\varepsilon>0$. Its threshold is uniform for nonempty lists of length $n$ or hulls with at most $n$ distinct relative facets. Shorter nonempty lists can be padded by repetition. Taking $s>1/\varepsilon$ gives $m\le n/s<\varepsilon n$. The geometric conversion lists exactly the distinct vertices of the extension. Composing the linear projections preserves image equality without adding inequalities. The planar equivalence is definitional. This check concerns the application of the imported uniform bounds and does not constitute a separate audit of their entire derivation.
