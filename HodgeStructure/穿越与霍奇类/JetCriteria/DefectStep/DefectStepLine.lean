import DefectStepBase

noncomputable section
namespace DefectStep

/-- The two coordinates of a product with a projective line. -/
structure Line (X Y : Graded) where
  e : X.V →ₗ[ℚ] Y.V
  h : X.V →ₗ[ℚ] Y.V
  p : Y.V →ₗ[ℚ] X.V
  q : Y.V →ₗ[ℚ] X.V
  eA (j : ℤ) (x : X.V) : x ∈ X.A j → e x ∈ Y.A (j - 1)
  hA (j : ℤ) (x : X.V) : x ∈ X.A j → h x ∈ Y.A (j + 1)
  qA (j : ℤ) (x : Y.V) : x ∈ Y.A j → q x ∈ X.A (j - 1)
  pe (x) : p (e x) = x
  ph (x) : p (h x) = 0
  qe (x) : q (e x) = 0
  qh (x) : q (h x) = x
  Le (x) : Y.L (e x) = e (X.L x) + h x
  Lh (x) : Y.L (h x) = h (X.L x)
  pL (x) : p (Y.L x) = X.L (p x)
  qL (x) : q (Y.L x) = p x + X.L (q x)

namespace Line
variable {X Y : Graded}

theorem first (D : Line X Y) (n : ℕ) (z : Y.V) :
    D.p ((Y.L ^ n) z) = (X.L ^ n) (D.p z) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp, D.pL, ih,
      mul_apply_eq_comp]

theorem second (D : Line X Y) (n : ℕ) (z : Y.V) :
    X.L (D.q ((Y.L ^ n) z)) =
      (X.L ^ (n + 1)) (D.q z) + (n : ℚ) • (X.L ^ n) (D.p z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' Y.L, mul_apply_eq_comp, D.qL, D.first, ih]
    rw [map_add, map_add, map_smul, pow_succ' X.L (n+1), mul_apply_eq_comp]
    rw [pow_succ' X.L n, mul_apply_eq_comp, Nat.cast_succ, add_smul, one_smul]
    simp only [mul_apply_eq_comp]
    ac_rfl

theorem rule (D : Line X Y) (n : ℕ) (x y : X.V) (z : Y.V)
    (step : X.L x = y)
    (hz : (Y.L ^ n) z = D.h x - D.e y) :
    (X.L ^ (n + 1)) (D.q z) = ((n : ℚ) + 1) • y := by
  have q := D.second n z
  rw [← D.first n, hz, map_sub, D.qh, D.qe, sub_zero, step,
    map_sub, D.ph, D.pe, zero_sub, smul_neg] at q
  rw [add_smul, one_smul]
  rw [← sub_eq_add_neg] at q
  exact ((sub_eq_iff_eq_add).mp q.symm).trans (add_comm _ _)

end Line
end DefectStep
