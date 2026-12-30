import KSFinalHdSeries

namespace KSFinal
namespace OneDet

open PowerSeries RamifiedJet

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Taylor coefficients in a moving direction, differentiated without
acting on the independent deformation parameter X. -/
noncomputable def taylor (D : Derivation ℚ K K) (x : K⟦X⟧) : ℕ → K⟦X⟧
  | 0 => x
  | n+1 => (((n+1 : ℕ) : ℚ)⁻¹) • vertical D (taylor D x n)

theorem tower_rule (D : Derivation ℚ K K) (x : K⟦X⟧) :
    TaylorRule (vertical D) (taylor D x) := by
  intro i
  rw [taylor]
  have hi : ((i+1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have he : (((i+1 : ℕ) : ℚ) : ℚ) •
        (((i+1 : ℕ) : ℚ)⁻¹ • vertical D (taylor D x i)) =
      vertical D (taylor D x i) := smul_inv_smul₀ hi _
  rw [Algebra.smul_def, map_natCast] at he
  exact he.symm

omit [Algebra ℚ K] in
theorem map_minor (d : ℕ) (h : ℕ → K⟦X⟧) (f g : Fin d → ℕ) (n : ℕ) :
    jet K n (minor h f g).det = (minor (jet K n ∘ h) f g).det := by
  rw [RingHom.map_det]
  rfl

/-- One moving-center principal determinant vanishes in the actual jet
ring if and only if every minor of its size vanishes at the same depth. -/
theorem jet_equivalence (D : Derivation ℚ K K) (x : K⟦X⟧) (d n : ℕ) :
    leading (jet K n ∘ taylor D x) d = 0 ↔
      ∀ f g : Fin d → ℕ, (minor (jet K n ∘ taylor D x) f g).det = 0 := by
  have e := series_minor D (taylor D x) (tower_rule D x) d n
  have el : jet K n (leading (taylor D x) d) =
      leading (jet K n ∘ taylor D x) d :=
    map_minor d _ (fun i => i.val) (fun i => i.val) _
  simp only [el, map_minor] at e
  exact e

end OneDet
end KSFinal
