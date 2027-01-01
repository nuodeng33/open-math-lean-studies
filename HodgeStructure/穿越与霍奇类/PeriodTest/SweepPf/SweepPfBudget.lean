import SweepPfPairs

/-! The linear bound on the full alternating pairing. The input space may
be taken to be F⁻¹/F¹. Only the flagged positions lie in F⁰/F¹. -/

noncomputable section
namespace SweepPf

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  {k : ℕ} (U : Submodule K E) [Module.Finite K U]

omit [Module.Finite K U] in
theorem flagged_independent (v : Slot k → E) (s : Finset (Slot k))
    (hv : ∀ i ∈ s, v i ∈ U) (h : LinearIndependent K v) :
    LinearIndependent K (fun i : s => (⟨v i, hv i i.property⟩ : U)) := by
  apply LinearIndependent.of_comp U.subtype
  exact h.comp (fun i : s => i.val) Subtype.val_injective

theorem flagged_bound (v : Slot k → E) (s : Finset (Slot k))
    (hv : ∀ i ∈ s, v i ∈ U) (h : LinearIndependent K v) :
    s.card ≤ Module.finrank K U := by
  simpa using (flagged_independent U v s hv h).fintype_card_le_finrank

theorem alternating_zero (Q : E →ₗ[K] E →ₗ[K] K) (v : Slot k → E)
    (s : Finset (Slot k)) (hv : ∀ i ∈ s, v i ∈ U)
    (h : Module.finrank K U < s.card) :
    ∑ σ, signed Q v σ = 0 := by
  rw [signed_sum]
  exact AlternatingMap.map_linearDependent _ v
    (fun hi => (not_le.mpr h) (flagged_bound U v s hv hi))

theorem min_degree (Q : E →ₗ[K] E →ₗ[K] K) (v : Slot k → E)
    (s : Finset (Slot k)) (hv : ∀ i ∈ s, v i ∈ U)
    (hn : ∑ σ, signed Q v σ ≠ 0) :
    2 * k - Module.finrank K U ≤ sᶜ.card := by
  have h := le_of_not_gt (fun hh => hn (alternating_zero U Q v s hv hh))
  rw [Finset.card_compl]
  simpa [Slot, Nat.mul_comm] using
    (Nat.sub_le_sub_left h (Fintype.card (Slot k)))

end SweepPf
