module

public import FixedXC.Bands
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Determinants with one or two variable rows. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

/-- The rows before slot `i` are left anchors, those after it are right anchors. -/
def anchor {r : ℕ} (L R : Fin r → Row r) (i : Fin r) (x : Row r) : ℝ :=
  Matrix.det (Matrix.of fun s ↦ if s < i then L s else if s = i then x else R s)

/-- An ordered determinant with the rows in two designated slots replaced. -/
def minor {r : ℕ} (p q : Fin r) (H : Fin r → Row r) (x y : Row r) : ℝ :=
  Matrix.det (Matrix.of (Function.update (Function.update H p x) q y))

end FixedXC
