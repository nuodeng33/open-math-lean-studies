import Mathlib.Tactic

namespace MF25.EighthInfinity

/-- The terms in x b and y a cancel in the translated sum. -/
theorem reflection_translation {R : Type*} [CommRing R] (x y m n h a b : R) :
    let σ := fun X Y M N : R => X * N + Y * M - 2 * X * Y
    let x' := x + 2 * a
    let y' := y + 2 * b
    let m' := m + 3 * a
    let n' := n + 3 * b
    let h' := h + x * b + y * a + 2 * a * b
    h' + σ x' y' m' n' = h + σ x y m n + 2 * m * b + 2 * n * a + 6 * a * b := by
  dsimp
  ring

theorem mixed_translation {F : Type*} [Field F] [CharZero F] (W U V : F) :
    W - 7 * U * V / 8 - 7 * V * U / 8 + 56 * (U / 8) * (V / 8) =
      W - 7 * U * V / 8 := by
  ring

/-- A nonzero coefficient of z^5 forces all three factors to be nonzero. -/
theorem fifth_nonvanishing {F : Type*} [Field F] [CharZero F] (B h p w A q : F)
    (hB : B = h * (-1 - 2 * p + 2 * w)) (hne : B ≠ 0) (he : 3 * h = A * q) :
    A ≠ 0 ∧ q ≠ 0 ∧ -1 - 2 * p + 2 * w ≠ 0 := by
  rw [hB] at hne
  have haq : A * q ≠ 0 := by
    rw [← he]
    exact mul_ne_zero (by norm_num) (left_ne_zero_of_mul hne)
  exact ⟨left_ne_zero_of_mul haq, right_ne_zero_of_mul haq, right_ne_zero_of_mul hne⟩

#print axioms reflection_translation
#print axioms mixed_translation
#print axioms fifth_nonvanishing

end MF25.EighthInfinity
