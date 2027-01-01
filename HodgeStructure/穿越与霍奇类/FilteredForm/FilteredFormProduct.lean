import FilteredFormEntry

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable {A : Type*} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem factor {S T : Matrix A A 𝕜} {i j : A} (h : (S*T) i j ≠ 0) :
    ∃ q, S i q ≠ 0 ∧ T q j ≠ 0 := by
  by_contra! hh
  apply h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq : S i q = 0
  · rw [hq,zero_mul]
  · rw [hh q hq,mul_zero]

theorem height {S : Matrix A A 𝕜} {w : A → ℤ}
    (hS : ∀ i j, S i j ≠ 0 → w j < w i) (m : ℕ) (i j : A)
    (hn : (S^m) i j ≠ 0) : w j + (m:ℤ) ≤ w i := by
  induction m generalizing i with
  | zero =>
    rw [pow_zero,Matrix.one_apply] at hn
    by_cases h : i = j
    · simp [h]
    · simp [h] at hn
  | succ m ih =>
    rw [pow_succ'] at hn
    obtain ⟨q,hq,hq'⟩ := factor hn
    have hu := hS i q hq
    have hv := ih q hq'
    omega

end FilteredForm
