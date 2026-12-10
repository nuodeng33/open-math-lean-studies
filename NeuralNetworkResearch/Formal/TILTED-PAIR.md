# Tilted pair for MAIS O48(1)

[Lean module](MAISTiltedPair.lean) · [Verification log](verification-tilted-pair.txt)

For sparsity $0<S<1$ and any alignment tolerance $\delta>0$, the independent two-feature model admits a single positive encoder row $(1,e)$ with alignment at least $1-\delta$ and population loss strictly below the aligned pair cost $v=(1-S)(1+3S)/12$.

The hidden ReLU reads $h=\operatorname{ReLU}(x+ey)$. With $\mu=(1-S)/2$, the decoder applies ReLU to both coordinates of the centered affine projection
$$
\mu\mathbf 1+\frac{(1,e)^{\mathsf T}}{1+e^2}\bigl(h-\mu(1+e)\bigr).
$$
The affine projection has expected squared error $v$. On the nonnegative input cube, decoder clipping can only reduce this error. At $(0,0)$ the first preactivation is $-\mu e(1-e)/(1+e^2)$. Its square, weighted by the atom's probability $S^2$, gives an explicit lower bound on the gain when $0<e<1$.

| Lean theorem | Claim |
| --- | --- |
| `MAIS.tilted_affine_expectation` | The affine pair loss equals the one-coordinate variance. |
| `MAIS.tilted_first_zero` | The first decoder preactivation at the all-zero input has the displayed value. |
| `MAIS.tilted_pair_bound` | The ReLU pair saves at least the clipping gain at the all-zero atom. |
| `MAIS.tilted_pair_strict` | Interior sparsity and tilt imply strict improvement. |
| `MAIS.tilted_row_alignment` | The squared alignment of the row $(1,e)$ is $1/(1+e^2)$ for $0\le e\le1$. |
| `MAIS.tilted_pair_witness` | For every positive tolerance, an admissible tilt gives the strict pair improvement. |

The pair calculation supplies one mixed row for every $1\le k<m$. In the full construction one adds $k-1$ pure rows that read distinct coordinates exactly, then predicts the remaining $m-k-1$ coordinates by their means. The pair alone covers the case $k=1$ with $m=2$. This module verifies the pair calculation and its alignment bound.

## Replay

With the pinned Lean toolchain and the local build path and pinned dependency paths in `LEAN_PATH`, run from this directory after building `MAISClipping`.

```sh
lean -o .lake/build/lib/lean/MAISTiltedPair.olean MAISTiltedPair.lean
```
