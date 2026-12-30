import KSFullLocalSizeCounts

namespace KSLocalSize
open CategoryTheory KSJet KSSlot
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
open KSKoszul (Box Both)
open KSRegular (simple)
variable {M : Type} [AddCommGroup M] [Module ℂ M] {A : Weight M}
    {X : V → M →+ M} {p : V} {i : ℤ}

variable (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

omit [FiniteDimensional ℂ M] in
theorem center (n : Module.finrank ℂ M=16) (i : ℤ) :
    Module.finrank ℂ (base M i)=profile 0 i := by
  by_cases h : i=0
  · subst i
    have t : base M 0=⊤ := top_unique (fun _ _ u => (u rfl).elim)
    rw [t,finrank_top,n]
    rfl
  have t : base M i=⊥ := bot_unique fun _ q => q h
  rw [t,finrank_bot]
  simp [profile,h]

theorem column (n : Module.finrank ℂ M=4) (i : ℤ) :
    Module.finrank ℂ (single M i)=profile 1 i := by
  rw [(west M i).finrank_eq,Module.finrank_pi_fintype]
  simp [unitCount,n,profile]

theorem entire (i : ℤ) :
    Module.finrank ℂ (paired ℂ i)=profile 2 i := by
  rw [(root ℂ i).finrank_eq,Module.finrank_pi,pairCount]
  rfl

end
end KSLocalSize