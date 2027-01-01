import PrymTables

namespace KSPrym

theorem no_weight_overlap (b : ℤ → ℕ)
    (sub : ∀ d, b d ≤ count (product fixedZero (dual fixedZero)) d)
    (hit : b 2 > 0 ∨ b (-2) > 0) : False := by
  have pos := sub 2
  have neg := sub (-2)
  rw [endomorphism] at pos neg
  simp [count] at pos neg
  omega

theorem narrow (b : ℤ → ℕ)
    (sub : ∀ d, b d ≤ count (product fixedZero (dual fixedZero)) d)
    (other : ∀ d, b d ≤ count (product kernelZero (dual kernelZero)) d) :
    (∀ d, d ≠ 0 → b d = 0) ∧ b 0 ≤ 2 := by
  constructor
  · intro d hd
    have no := other d
    rw [kernel_end] at no
    by_cases p : (-2 : ℤ) = d
    · subst d
      by_contra bad
      exact no_weight_overlap b sub (Or.inr (by omega))
    by_cases q : (2 : ℤ) = d
    · subst d
      by_contra bad
      exact no_weight_overlap b sub (Or.inl (by omega))
    have o : (0 : ℤ) ≠ d := Ne.symm hd
    simp [count, p, o, q] at no
    exact no
  · have h := other 0
    rw [kernel_end] at h
    exact h

theorem sizes :
    count (product fixedZero kernelZero) (-2) = 54 ∧
    count (product fixedZero kernelZero) (-1) = 16 ∧
    count (product fixedZero kernelZero) 1 = 16 ∧
    count (product fixedMinus kernelMinus) 1 = 88 ∧
    count (product fixedMinus kernelMinus) 2 = 10 := by
  repeat rw [at_zero]
  repeat rw [at_minus]
  decide

end KSPrym