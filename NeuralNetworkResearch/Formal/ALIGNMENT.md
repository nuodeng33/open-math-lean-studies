# O48(2) formal verification

The Lean formalization checks the two local minima from the printed part (2)
using two inputs, one hidden unit, and sparsity $S=1/2$. The objective uses
`MAIS.pairExpectation` for the original independent sparse-uniform law. Its
four terms cover the origin, the two uniform axes, and the uniform square.
[Lean module](MAISAlignment.lean) · [Printed problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O48.md)

The parameter space is `Fin 7 → ℝ`, with coordinates ordered as the two
encoder weights, one encoder bias, two decoder weights, and two decoder
biases. The loss applies a ReLU in each layer. The monosemanticity index
is the larger squared weight divided by the squared norm of the single
encoder row, with value one for the zero row.

- `MAIS.Alignment.constant_loss` integrates the error for any two constant
  predictions exactly under the population law.
- `MAIS.Alignment.o48_part2_witnesses` verifies the explicitly named
  witnesses $(1,0,-3,0,0,1/4,1/4)$ and $(1,1,-3,0,0,1/4,1/4)$.
  They have alignment one and one half, respectively, and both losses
  are $5/24$.
- `MAIS.Alignment.o48_part2` proves the existence of distinct local minima
  with the required alignment and loss gap. The open neighborhood belongs
  to the full seven-dimensional parameter space, and the hidden unit is
  inactive throughout that neighborhood on the full input square.

The stronger full-rank construction remains a classical proof.
[Full-rank construction](../MAIS-O48/FRONTIER-JUMP.md)

The compilation log records the pinned Lean check and theorem axiom audit.
[Verification log](verification-alignment.txt)
