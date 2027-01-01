import SweepPfBudget

/-! At each coefficient of a total cochain, allow arbitrary finite linear
combinations. Only the actual number of 1-form positions is counted. -/

noncomputable section
namespace SweepPf

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  {k : ℕ} (U : Submodule K E)

abbrev Perms (k : ℕ) := Equiv.Perm (Slot k)

/-- A complete array of ordered signed pairings for one coefficient. -/
def contributions (Q : E →ₗ[K] E →ₗ[K] K) (k degree : ℕ) :
    Set (Perms k → K) :=
  {f | ∃ (v : Slot k → E) (s : Finset (Slot k)),
    (∀ i ∈ s, v i ∈ U) ∧ sᶜ.card ≤ degree ∧ signed Q v = f}

variable [Module.Finite K U]

theorem contribution_zero (Q : E →ₗ[K] E →ₗ[K] K) (degree : ℕ)
    (hd : degree < 2 * k - Module.finrank K U)
    {f : Perms k → K} (hf : f ∈ contributions U Q k degree) :
    ∑ σ, f σ = 0 := by
  obtain ⟨v,s,hv,hs,rfl⟩ := hf
  by_contra h
  exact (not_le.mpr hd) ((min_degree U Q v s hv h).trans hs)

theorem coefficient_zero (Q : E →ₗ[K] E →ₗ[K] K) (degree : ℕ)
    (hd : degree < 2 * k - Module.finrank K U)
    {f : Perms k → K} (hf : f ∈ Submodule.span K (contributions U Q k degree)) :
    ∑ σ, f σ = 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact contribution_zero U Q degree hd hx
  | zero => simp
  | add x y _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | smul c x _ hx => simp [← Finset.mul_sum, hx]

end SweepPf
