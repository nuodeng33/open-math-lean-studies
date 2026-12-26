module

public import TensorFrontiers.TR19.FourNine.Test
public import TensorFrontiers.TR19.Hopf.NineCoefficient

/-! The four zeros are obtained for a single first argument. Their second
arguments are mutually orthogonal. Their third arguments may differ. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Matrix

namespace TensorFrontiers.TR19.FourNine

open Hopf

theorem nine_zero (hs : Many.ZeroProperty 9) (f : Point 5 → Point 5 → Point 6 → Point 7)
    (hf : Continuous (fun w : Point 5 × Point 5 × Point 6 => f w.1 w.2.1 w.2.2))
    (hx : ∀ x y z, f (-x) y z = -f x y z)
    (hy : ∀ x y z, f x (-y) z = -f x y z)
    (hz : ∀ x y z, f x y (-z) = -f x y z) :
    ∃ (x : Point 5) (y : Fin 4 → Point 5) (z : Fin 4 → Point 6),
      x ≠ 0 ∧ (∀ i, y i ≠ 0) ∧ (∀ i, z i ≠ 0) ∧
      (∀ i j, i ≠ j → y i ⬝ᵥ y j = 0) ∧ (∀ i, f x (y i) (z i) = 0) :=
  test f hf hx hy hz hs coefficient

end TensorFrontiers.TR19.FourNine
