module

public import LogRank.SignalSingleton

/-! A uniform budget is equivalent to the original log-rank
conjecture. This does not give such a budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

def Test : Prop := ∃ A p : ℕ, ∀ R : ℕ, Rule R (A*height R^p)

theorem price (A p R : ℕ) :
    height R*(payment R (A*height R^p)+height R)+4 ≤
      6200*(A+2)*height R^(p+2) := by
  let h := height R
  have hp : 1 ≤ h := height_pos _
  have hz : 1 ≤ h^p := one_le_pow₀ hp
  have hm : A*h^p+2 ≤ (A+2)*h^p := by rw [add_mul]; omega
  have ht : 2+h ≤ 3*h := by omega
  have hx := Nat.mul_le_mul ht (Nat.mul_le_mul_left 2048 hm)
  have hj : expense (A*h^p) = 2048*(A*h^p+2) := by
    unfold expense Correlation.exponent
    ring
  unfold payment
  rw [hj]
  change h*((2+h)*(2048*(A*h^p+2))+4+h)+4 ≤ 6200*(A+2)*h^(p+2)
  rw [pow_add]
  nlinarith only [Nat.mul_le_mul_left h hx, Nat.mul_le_mul_left (h^2) hz,
    Nat.zero_le (A*h^p*h^2),show h ≤ h^2 by nlinarith, hp]

theorem claim_iff_signal : Claim ↔ Test := by
  constructor
  · intro hc
    obtain ⟨A,p,h⟩ := claim_iff_polyCost.mp hc
    refine ⟨A,p,fun R X Y _ _ _ _ f hf => ?_⟩
    exact of_protocol ((h X Y f).weaken
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_mono hf) _)))
  rintro ⟨A,p,h⟩
  apply claim_iff_polyCost.mpr
  exact ⟨6200*(A+2),p+2,fun X Y _ _ f =>
    ((h _).protocol X Y f le_rfl).weaken (price A p _)⟩

end LogRank.Signal
