module

public import TensorFrontiers.TR19.Hopf.Many.Sphere
public import TensorFrontiers.TR19.Hopf.FiveTest

/-! Two simultaneous zeros with orthogonal second vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19.Hopf

theorem five_zero {c : ℕ} (hc : c = 5 ∨ c = 6)
    (f : Point 3 → Point 3 → Point c → Point (c+1))
    (hf : Continuous (fun w : Point 3 × Point 3 × Point c => f w.1 w.2.1 w.2.2))
    (hx : ∀ x y z, f (-x) y z = - f x y z)
    (hy : ∀ x y z, f x (-y) z = - f x y z)
    (hz : ∀ x y z, f x y (-z) = - f x y z) :
    ∃ (x y : Point 3) (z : Point c) (u : Point 3) (v : Point c),
      x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧
      y ⬝ᵥ u = 0 ∧ f x y z = 0 ∧ f x u v = 0 :=
  five_zero_of_many (Many.zero_property 5) hc f hf hx hy hz

end TensorFrontiers.TR19.Hopf
