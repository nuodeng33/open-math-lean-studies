import KSFinalMixing

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


variable {I : Type} {K : I → IntermediateField ℚ ℝ}

namespace FamilyData
variable (F : FamilyData K d)

def conditions : Vec8 →ₗ[ℚ] Bundle K × Bundle K :=
  (LinearMap.pi fun i => dotS (K i).toSubalgebra.toSubmodule d
    (fun j => ⟨F.x i j,F.left i j⟩)).prod
  (LinearMap.pi fun i => dotS (K i).toSubalgebra.toSubmodule d
    (fun j => ⟨F.y i j,F.right i j⟩))

theorem obstruction [FiniteDimensional ℚ (Bundle K)] (hd : d ≠ 0)
    (h : Module.finrank ℚ (Bundle K) < 4) :
    ∃ v : Vec8, v≠0 ∧ (∀ i, intertwines ℝ d (F.x i) (F.y i) (vecQ d v)) ∧
      ¬universal ℝ d (vecQ d v) := by
  have hn : ¬Function.Injective F.conditions := by
    intro h'
    have ht := LinearMap.finrank_le_finrank_of_injective h'
    rw [Module.finrank_pi,Fintype.card_fin,Module.finrank_prod] at ht
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hn
  obtain ⟨v,hv⟩ := not_forall.mp hn
  obtain ⟨h0,hne⟩ := not_imp.mp hv
  refine ⟨v,hne,fun i => ?_,fun hu => hne ?_⟩
  · apply transverse
    · rw [← dotS_val (K i).toSubalgebra.toSubmodule _ _ (F.left i)]
      exact congrArg (fun w : Bundle K × Bundle K => (w.1 i).val) h0
    · rw [← dotS_val (K i).toSubalgebra.toSubmodule _ _ (F.right i)]
      exact congrArg (fun w : Bundle K × Bundle K => (w.2 i).val) h0
  · funext i
    have he := weightedInverse hd v i
    change KSFull.pairing (eV d i) (vecQ d v) / nuV d i = v i at he
    rw [orthogonal_universal ℝ hd _ hu,zero_div] at he
    exact he.symm

theorem needed (hd : d ≠ 0) (h : F.complete) : enough (Bundle K) := by
  intro hf
  by_contra! hm
  obtain ⟨v,_,hv,hx⟩ := F.obstruction hd hm
  exact hx ((h _).mp hv)

end FamilyData

theorem fields_all [Finite I] (hd : 0<d) (K : I → IntermediateField ℚ ℝ) :
    (∃ F : FamilyData K d, F.all) ↔ enough (Bundle K) := by
  constructor
  · rintro ⟨F,h⟩
    exact F.needed hd.ne' (F.all_complete h)
  · intro h
    have : Nonempty I := by
      by_contra! hi
      have hn := h inferInstance
      rw [Module.finrank_zero_of_subsingleton] at hn
      omega
    obtain ⟨r,hr⟩ := readings_exist h
    exact r.family_exists hd hr

theorem fields_complete [Finite I] (hd : 0<d) (K : I → IntermediateField ℚ ℝ) :
    (∃ F : FamilyData K d, F.complete) ↔ enough (Bundle K) := by
  constructor
  · rintro ⟨F,h⟩
    exact F.needed hd.ne' h
  · intro h
    obtain ⟨F,hF⟩ := (fields_all hd K).mpr h
    exact ⟨F,F.all_complete hF⟩

/-- The total field degree is the exact threshold for all rational tensor
    orders simultaneously. Neither the frames nor the tested directions
    are free linear-information oracles. -/
theorem total_degree [Fintype I] (hd : 0 < d) (K : I → IntermediateField ℚ ℝ)
    [∀ i, FiniteDimensional ℚ (K i)] :
    ((∃ F : FamilyData K d, F.all) ↔ 4 ≤ ∑ i, Module.finrank ℚ (K i)) ∧
    ((∃ F : FamilyData K d, F.complete) ↔ 4 ≤ ∑ i, Module.finrank ℚ (K i)) := by
  have h : enough (Bundle K) ↔ 4 ≤ ∑ i, Module.finrank ℚ (K i) := by
    have he : Module.finrank ℚ (Bundle K) = ∑ i, Module.finrank ℚ (K i) :=
      Module.finrank_pi_fintype ℚ
    exact ⟨fun hh => he ▸ hh inferInstance,fun hh _ => he.symm ▸ hh⟩
  exact ⟨(fields_all hd K).trans h,(fields_complete hd K).trans h⟩

end Budget
end
end KSFinal
