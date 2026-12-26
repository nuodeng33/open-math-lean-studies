module

public import TensorFrontiers.TR19.Small.Table

/-! Integer mass obtained from complete multiplication blocks and a final rectangle. -/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.Small

noncomputable def tiled (d a b c : ℕ) : ℕ :=
  a * (b / d * d) + score a (b % d) (min d (b % d + (c - b)))

end TensorFrontiers.TR19.Small
