import KSFinalLLow

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



def one (F : FamilyData K d) (i : I) : FamilyData (fun _ : Unit => K i) d where
  x _ := F.x i
  y _ := F.y i
  left _ := F.left i
  right _ := F.right i
  norm_left _ := F.norm_left i
  norm_right _ := F.norm_right i
  orthogonal _ := F.orthogonal i

theorem base_coords (E : IntermediateField ℚ ℝ) (i j : Fin 8) :
    axis ℝ i j ∈ E := by
  unfold axis
  rw [Pi.single_apply]
  split
  · exact E.one_mem
  exact E.zero_mem

open scoped Classical in
def fill (i : I) (G : FamilyData (fun _ : Unit => K i) d) : FamilyData K d where
  x j := if j=i then G.x () else axis ℝ 1
  y j := if j=i then G.y () else axis ℝ 2
  left j k := by
    split
    · subst j;exact G.left () k
    exact base_coords _ _ _
  right j k := by
    split
    · subst j;exact G.right () k
    exact base_coords _ _ _
  norm_left j := by
    split
    · exact G.norm_left ()
    simp [axis,vDot]
  norm_right j := by
    split
    · exact G.norm_right ()
    simp [axis,vDot]
  orthogonal j := by
    split
    · exact G.orthogonal ()
    simp [axis,vDot]

theorem single_dimension (E : IntermediateField ℚ ℝ) [FiniteDimensional ℚ E] :
    Module.finrank ℚ (Bundle (fun _ : Unit => E)) = Module.finrank ℚ E := by
  rw [show Module.finrank ℚ (Bundle (fun _ : Unit => E)) =
    ∑ _ : Unit, Module.finrank ℚ E from Module.finrank_pi_fintype ℚ]
  simp

theorem point_low (F : FamilyData K d) (hd : 0<d) (i : I)
    [FiniteDimensional ℚ (K i)] (hl : Module.finrank ℚ (K i) ≤ 2) :
    observedQ∈generatedByTwo d (F.x i) (F.y i) ∧
    zL ℚ∈generatedByTwo d (F.x i) (F.y i) ∧
    wanted d∈periodMaps d (F.x i) (F.y i) := by
  have hh := low_free (one F i) hd (by rw [single_dimension];exact hl)
  rw [singleton_products,singleton_maps] at hh
  exact hh

theorem point_threshold (K : I → IntermediateField ℚ ℝ)
    [∀ i, FiniteDimensional ℚ (K i)] (hd : 0<d) :
    (∃ F : FamilyData K d, ∃ i, observedQ∉generatedByTwo d (F.x i) (F.y i)) ↔
      ∃ i, 3 ≤ Module.finrank ℚ (K i) := by
  constructor
  · rintro ⟨F,i,h⟩
    refine ⟨i,?_⟩
    by_contra! hh
    exact h (point_low F hd i (by omega)).1
  rintro ⟨i,hi⟩
  have hh : enough₃ (Bundle (fun _ : Unit => K i)) := by
    intro _
    rw [single_dimension]
    exact hi
  obtain ⟨G,hG⟩ := three_enough (fun _ : Unit => K i) hd hh
  refine ⟨fill i G,i,?_⟩
  have ht := hG.2.1
  rw [singleton_products] at ht
  simpa only [fill,ite_eq_left rfl,ite_true] using ht

theorem law [Fintype I] [Nonempty I] (K : I → IntermediateField ℚ ℝ)
    [∀ i, FiniteDimensional ℚ (K i)] (hd : 0<d) :
    ((∃ F : FamilyData K d, F.all) ↔ 4 ≤ ∑ i, Module.finrank ℚ (K i)) ∧
    ((∃ F : FamilyData K d, F.sharp) ↔ 3 ≤ ∑ i, Module.finrank ℚ (K i)) ∧
    ((∃ F : FamilyData K d, observedQ∉F.products) ↔ 3 ≤ ∑ i, Module.finrank ℚ (K i)) ∧
    ((∃ F : FamilyData K d, ∃ i, observedQ∉generatedByTwo d (F.x i) (F.y i)) ↔
      ∃ i, 3 ≤ Module.finrank ℚ (K i)) := by
  have he : Module.finrank ℚ (Bundle K) = ∑ i, Module.finrank ℚ (K i) :=
    Module.finrank_pi_fintype ℚ
  have hn : enough₃ (Bundle K) ↔ 3 ≤ ∑ i, Module.finrank ℚ (K i) :=
    ⟨fun h => he ▸ h inferInstance,fun h _ => he.symm ▸ h⟩
  obtain ⟨a,b,_⟩ := common_threshold K hd
  exact ⟨(total_degree hd K).1,a.trans hn,b.trans hn,point_threshold K hd⟩

end Low
end
end KSFinal
