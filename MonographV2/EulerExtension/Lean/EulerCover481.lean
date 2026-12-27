import EulerSpace481

/-! Verify that the local system on the total space is obtained by pulling
back the same two-sheet orientation cover, including the covering property. -/
namespace MultiplicationBudget.DropUnion.Twisted481.Euler
open Set CategoryTheory
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {B X Y I : Type} [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace I]

abbrev baseChange (f : Y → B) (p : X → B) := {z : Y × X // f z.1 = p z.2}

def forget (f : Y → B) (p : X → B) (z : baseChange f p) : Y := z.val.1

lemma baseChange_chart (f : Y → B) (hf : Continuous f) (p : X → B)
    (U : Set B) (H : p ⁻¹' U ≃ₜ U × I) (hh : ∀ x, (H x).1.val = p x) :
    ∃ E : (forget f p ⁻¹' (f ⁻¹' U)) ≃ₜ (f ⁻¹' U) × I,
      ∀ x, (E x).1.val = forget f p x := by
  let liftX (w : forget f p ⁻¹' (f ⁻¹' U)) : p ⁻¹' U :=
    ⟨w.val.val.2,show p w.val.val.2 ∈ U from w.val.property ▸
      (show f w.val.val.1 ∈ U from w.property)⟩
  let down (u : f ⁻¹' U) : U := ⟨f u,u.property⟩
  let a (w : forget f p ⁻¹' (f ⁻¹' U)) : ↥(f ⁻¹' U) × I :=
    (⟨w.val.val.1,w.property⟩, (H (liftX w)).2)
  have base (u : f ⁻¹' U) (i : I) :
      f u = p (H.symm (down u,i)) := by
    rw [←hh,H.apply_symm_apply]
  let b (w : ↥(f ⁻¹' U) × I) : forget f p ⁻¹' (f ⁻¹' U) :=
    ⟨⟨(w.1.val,(H.symm (down w.1,w.2)).val),base w.1 w.2⟩,w.1.property⟩
  have left (w : forget f p ⁻¹' (f ⁻¹' U)) : b (a w) = w := by
    have h : (down (a w).1,(a w).2) = H (liftX w) :=
      Prod.ext (Subtype.ext ((show f w.val.val.1 = p w.val.val.2 from w.val.property).trans
        (hh (liftX w)).symm)) rfl
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change (H.symm (down (a w).1,(a w).2)).val = _
    rw [h,H.symm_apply_apply]
  have right (w : ↥(f ⁻¹' U) × I) : a (b w) = w := by
    have h : liftX (b w) = H.symm (down w.1,w.2) := rfl
    refine Prod.ext rfl ?_
    change (H (liftX (b w))).2 = w.2
    rw [h,H.apply_symm_apply]
  have hx : Continuous liftX :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).snd).subtype_mk _
  have hu : Continuous down := (hf.comp continuous_subtypeVal).subtype_mk _
  have ca : Continuous a :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).fst.subtype_mk _).prodMk
      (H.continuous.comp hx).snd
  have cb : Continuous b :=
    (((continuous_subtypeVal.comp continuous_fst).prodMk (continuous_subtypeVal.comp
      (H.symm.continuous.comp ((hu.comp continuous_fst).prodMk continuous_snd)))).subtype_mk _).subtype_mk _
  exact ⟨⟨⟨a,b,left,right⟩,ca,cb⟩,fun _ => rfl⟩

theorem baseChange_cover (f : Y → B) (hf : Continuous f) (p : X → B)
    (hp : IsCoveringMap p) : IsCoveringMap (forget f p) := by
  intro y
  obtain ⟨hi,U,hy,ho,_,H,hH⟩ := hp (f y)
  obtain ⟨E,hE⟩ := baseChange_chart f hf p U H hH
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ↥(p ⁻¹' {f y}))
  exact ⟨hi,f ⁻¹' U,hy,ho.preimage hf,
    (ho.preimage hf).preimage continuous_subtypeVal.fst,E,hE⟩

theorem total_isCoveringMap : IsCoveringMap forgetTotal :=
  baseChange_cover (fun v : Total => v.val.1) continuous_subtypeVal.fst
    basePlane basePlane_isCoveringMap

theorem total_epi : Epi (chains overTotal) := by
  apply epi_relative_lifts coeff forgetTotal total_isCoveringMap
  intro v
  obtain ⟨a,_,_,ha⟩ := two_over_total v
  exact ⟨a,(ha a).mpr (Or.inl rfl)⟩

#print axioms total_isCoveringMap
#print axioms total_epi
end
end MultiplicationBudget.DropUnion.Twisted481.Euler
