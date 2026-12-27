# Fixed lower coefficients on the degree-56 face

For every real polynomial $P$ of degree at most 55, a single $\delta>0$ works for both signs. For $0<|\epsilon|<\delta$ the polynomial $P+\epsilon X^{56}$ is computable in eight products. Its lower coefficients agree exactly with those of $P$. The [final theorem](Lean/AllAxes56/All.lean) also gives the coefficient-vector formulation and the strict improvement on the distance bound away from the face.

The [table](Lean/AllAxes56/Table.lean) uses 74 signed certificates. The [reduction](../Boundary56/Lean/AllAxes56/Transfer.lean) also covers the separate cases of low degree and degree 55. The input digests of all 455 reduction modules and the 149 modules in the [signed cases](../AxisCaseReceipts/README.md) must agree on all 75 common dependencies. The remaining two modules are compiled from source.

Use `python -B fixed_lines.py` to verify the source coverage. The [joint check](../../.github/workflows/fixed-lines.yml) runs the stock checker on the 382 modules outside the signed-case graph and audits their declarations.
