import FirstPoleTiedWeights

/-! Factor the two successive scales into small parameters, without assuming the value group has fractional powers. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem factor_scales [IsAlgClosed K] (V : Valuation K Γ) (ρ μ : K)
    (hρ : ρ≠0) (hμ : μ≠0) (small : V μ<1) (prior : V (ρ^2/μ)<1) :
    ∃ a b : K,a≠0 ∧ b≠0 ∧ V a<1 ∧ V b<1 ∧
      ∀ n m : ℕ,ρ^n*μ^m=a^n*b^(n+2*m) := by
  obtain ⟨b,h⟩ := IsAlgClosed.exists_pow_nat_eq μ (by decide : 0<(2:ℕ))
  have hb : b≠0 := fun e => hμ (by rw [←h,e];norm_num)
  refine ⟨ρ/b,b,div_ne_zero hρ hb,hb,?_,?_,?_⟩
  · apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : (2:ℕ)≠0)).mp
    rw [←map_pow,div_pow,h,one_pow]
    exact prior
  · apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : (2:ℕ)≠0)).mp
    rw [←map_pow,h,one_pow]
    exact small
  intro n m
  rw [pow_add,pow_mul,h,←mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hb)]

theorem small_square (V : Valuation K Γ) {ρ : K} (h : V ρ<1) : V (ρ^2)<1 := by
  rw [map_pow]
  simpa only [one_pow] using
    (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : (2:ℕ)≠0)).mpr h

#print axioms factor_scales
#print axioms small_square
end
end MultiplicationBudget.BReflection.Balanced.Blowup
