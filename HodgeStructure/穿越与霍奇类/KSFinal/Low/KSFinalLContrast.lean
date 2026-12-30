import KSFinalLPoint

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



abbrev rational (n : ℕ) := fun _ : Fin n => (⊥ : IntermediateField ℚ ℝ)

def individuallyFree (F : FamilyData K d) := ∀ i,
    observedQ∈generatedByTwo d (F.x i) (F.y i) ∧
    zL ℚ∈generatedByTwo d (F.x i) (F.y i) ∧
    wanted d∈periodMaps d (F.x i) (F.y i)

theorem individually_of_two (hd : 0<d) (F : FamilyData K d)
    [∀ i, FiniteDimensional ℚ (K i)] (h : ∀ i, Module.finrank ℚ (K i) ≤ 2) :
    individuallyFree F :=
  fun i => point_low F hd i (h i)

theorem sharp_of_all (hd : 0<d) (F : FamilyData K d) (hF : F.all) : F.sharp := by
  obtain ⟨_,ha,hb,hc⟩ := F.all_tests hd hF
  refine ⟨ha,?_,?_,hb,hc⟩
  · exact fun h => one_ne_zero (certificate_observed.symm.trans (ha _ h))
  · intro h
    have hh := ha _ h
    rw [certificate_raw] at hh
    norm_num at hh

/-- Individual free solutions at every sample can coexist with strict
    common failure, even for a family testing every rational tensor. -/
theorem rational_contrast (hd : 0<d) :
    (∀ F : FamilyData (rational 2) d, observedQ ∈ F.products ∧
      zL ℚ∈F.products ∧ wanted d∈F.maps) ∧
    (∃ F : FamilyData (rational 3) d, individuallyFree F ∧ F.sharp ∧ ¬F.complete ∧ ¬F.all) ∧
    (∃ F : FamilyData (rational 4) d, individuallyFree F ∧ F.sharp ∧ F.all) := by
  have rationalLow (n : ℕ) (F : FamilyData (rational n) d) : individuallyFree F :=
    individually_of_two hd F (fun _ => by simp [rational,IntermediateField.finrank_bot])
  obtain ⟨⟨G,hG⟩,hh⟩ := rationals_three hd
  obtain ⟨U,hU⟩ := rationals_four hd
  refine ⟨fun F => low_free F hd ?_,⟨G,rationalLow 3 G,hG,hh G⟩,
    U,rationalLow 4 U,sharp_of_all hd U hU,hU⟩
  rw [show Module.finrank ℚ (Bundle (rational 2)) =
      ∑ i, Module.finrank ℚ (rational 2 i) from Module.finrank_pi_fintype ℚ]
  simp [rational,IntermediateField.finrank_bot]

end Low
end
end KSFinal
