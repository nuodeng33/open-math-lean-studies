import KSFinalHdSign

namespace KSFinal
namespace HalfDensity

open Finset

open Module
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℚ E] [Module ℚ F] [FiniteDimensional ℚ E]

omit [FiniteDimensional ℚ E] in
theorem no_miss (U V : Subspace ℚ E) (e : F) (C : E → E → F)
    (h : ¬ ∃ ξ : Module.Dual ℚ F, ξ ≠ 0 ∧ ξ e = 0) :
    Submodule.span ℚ (supplied U V e C) = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro ξ m
  rw [Submodule.mem_bot]
  by_contra nz
  have me : e ∈ supplied U V e C := .inl rfl
  exact h ⟨ξ,nz,(Submodule.mem_dualAnnihilator _).mp m _ (Submodule.subset_span me)⟩

/-- No dimension of a computed kernel is postulated. The only
structural input is the disjoint-block action in the chosen coordinates. -/
theorem finite (c h : ℕ → ℕ) (r : ℕ)
    (U V : Subspace ℚ E) (e : F) (C : E → E → F)
    (p : ∀ m, h m = powers c m)
    (g : Measured e C Fin.val (multiplicities c r))
    (large : h r + threshold h r < finrank ℚ U + finrank ℚ V) :
    Submodule.span ℚ (supplied U V e C) = ⊤ := by
  by_cases x : ∃ ξ : Module.Dual ℚ F, ξ ≠ 0 ∧ ξ e = 0
  · obtain ⟨ξ,nz,z⟩ := x
    obtain ⟨l,_,_⟩ := g ξ nz z
    rw [funext p] at large
    exact recovery_from_counts c r U V e C (l.finrank_eq.trans (power_size c r)) g large
  exact no_miss U V e C x

theorem deficit (c h : ℕ → ℕ) (r : ℕ)
    (U : Subspace ℚ E) (A : Subspace ℚ F) (e : F) (C : E → E → F)
    (p : ∀ m, h m = powers c m)
    (g : Measured e C Fin.val (multiplicities c r))
    (he : e ∈ A) (hC : ∀ x ∈ U, ∀ y ∈ U, C x y ∈ A)
    (fail : A ≠ ⊤) :
    2 * finrank ℚ U ≤ h r + threshold h r := by
  by_contra! bad
  apply fail
  apply top_unique
  rw [← finite c h r U U e C p g (by omega)]
  apply Submodule.span_le.mpr
  rintro _ (rfl|⟨x,hx,y,hy,rfl⟩)
  · exact he
  exact hC x hx y hy

end HalfDensity
end KSFinal
