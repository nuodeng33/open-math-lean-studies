import ShortSpanSmall

namespace ShortSpan

open Module

universe u
variable {I : Type u} {G : Type*} [Fintype I] [Group G]
    (ρ : G →* Equiv.Perm I) (a : I → ℤ)

def sees (D N : ℕ) : Prop :=
  ∀ (Y : Type u) [AddCommGroup Y] [Module ℚ Y] [FiniteDimensional ℚ Y],
    finrank ℚ Y < D →
    ∀ (f : full (orbit ρ a) →ₗ[ℚ] Y),
      (∀ g : G, ∃ A : Y →ₗ[ℚ] Y, ∀ x, f (actOnFull ρ a g x) = A (f x)) →
      (∀ x : full (orbit ρ a), x.val ∈ lift '' shortSet (orbit ρ a) N → f x = 0) → f = 0

theorem detected {D N : ℕ} (hr : gap (orbit ρ a) N < D) (h : sees ρ a D N) :
    short (orbit ρ a) N = full (orbit ρ a) := by
  let B := small ρ a N
  have hzero : B.mkQ = 0 := by
    apply h _ ((quotient_rank ρ a N).trans_lt hr)
    · intro g
      exact ⟨B.mapQ B _ (small_stable ρ a N g), fun x => rfl⟩
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero B).mpr (Submodule.subset_span hx)
  refine le_antisymm inside ?_
  intro x hx
  have he : (⟨x,hx⟩ : full (orbit ρ a)) ∈ B :=
    (Submodule.Quotient.mk_eq_zero B).mp (by
      change B.mkQ ⟨x,hx⟩ = 0
      rw [hzero, LinearMap.zero_apply])
  exact he

end ShortSpan
