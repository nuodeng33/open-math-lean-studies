import SevenTransitionInputs

/-! The original table has no linear displacement. At the nil table the
marked block is exactly the derivative of the fixed model and the remaining
block is minus the active-target projection. -/
namespace StructureCompetition.Physical45.CompensationRoots
open Transition45 Marks45
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000

theorem nil_table_flat (a b c : ℝ) :
    HasFDerivAt (physicalTable a b c) (0 : ℝ →L[ℝ] TableEntries) 0 := by
  have h2 := ((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (-a)
  have h3 := ((hasDerivAt_id' (0:ℝ)).pow 3).const_mul (-b)
  have h4 := (hasDerivAt_id' (0:ℝ)).pow 4
  have h : HasDerivAt (physicalTable a b c) 0 0 := by
    norm_num at h2 h3 h4
    change HasDerivAt (fun τ => (-a*τ^2,-b*τ^3,-c*τ^4,τ^4)) (0,0,0,0) 0
    simpa using h2.prodMk (h3.prodMk ((h4.const_mul (-c)).prodMk h4))
  simpa using h.hasFDerivAt

theorem transition_derivative (a b c : ℝ) (p : Along) (s : Transition45.Shape)
    (z : Marks45.Chart) (v : Params) (d : Marks45.Chart) :
    fderiv ℝ (transitionSystem a b c) (((0,p),s),z) (v,d) =
      fderiv ℝ (model 0) z d - transitionTarget v := by
  let x : Source Marks45.Chart := (((0,p),s),z)
  have h := hasFDerivAt_id (𝕜:=ℝ) x
  have ht := (nil_table_flat a b c).comp x h.fst.fst.fst
  have hm := (model_smooth.differentiable (by simp) (0,z)).hasFDerivAt
  have eq := (show HasFDerivAt (fun q : TableEntries × Marks45.Chart => model q.1 q.2)
      (fderiv ℝ (fun q : TableEntries × Marks45.Chart => model q.1 q.2) (0,z))
      (physicalTable a b c 0,z) by rw [table_zero]; exact hm).comp x (ht.prodMk h.snd)
  have ep := targetLinear.hasFDerivAt.comp x h.fst
  have hsub := eq.sub ep
  have hnil := hm.comp z ((hasFDerivAt_const (𝕜:=ℝ) (0:TableEntries) z).prodMk
    (hasFDerivAt_id (𝕜:=ℝ) z))
  have k := (transition_model_analytic a b c x).differentiableAt.hasFDerivAt.unique hsub
  have j := hnil.fderiv
  change fderiv ℝ (model 0) z = _ at j
  rw [k,j]
  rfl

theorem actual_normals_still (a b c : ℝ) (p : Along) (s : Transition45.Shape)
    (z : Site → Marks45.Chart) (L : Fin 3 → Active →L[ℝ] ℝ) :
    Still (actualNormals a b c ((0,p),s) z L) := by
  have h : transitionTarget ((1,0),0) = 0 := map_zero active_split.symm
  have e (u : Marks45.Chart) :
      fderiv ℝ (transitionSystem a b c) (((0,p),s),u) (((1,0),0),0) = 0 := by
    rw [transition_derivative,h,map_zero,sub_zero]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change piCLM (motion (transitionSystem a b c) ((0,p),s) (z contactSite) ((1,0),0)) = 0
    rw [motion,e,neg_zero,map_zero,map_zero]
  change L j (fderiv ℝ (transitionSystem a b c) (((0,p),s),z (mixed j)) (((1,0),0),0)) = 0
  rw [e,map_zero]

theorem nil_regular_iff (a b c : ℝ) (p : Along) (s : Transition45.Shape)
    (z : Marks45.Chart) :
    Transition45.Regular (transitionSystem a b c) (((0,p),s),z) ↔
    Marks45.Regular (model 0) z := by
  have he : fderiv ℝ (transitionSystem a b c) (((0,p),s),z) ∘L
      ContinuousLinearMap.inr ℝ Params Marks45.Chart = fderiv ℝ (model 0) z := by
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (transitionSystem a b c) (((0,p),s),z) (0,v) = _
    rw [transition_derivative,← targetLinear_eq,map_zero,sub_zero]
  unfold Transition45.Regular
  rw [he]
  constructor
  · rintro ⟨L,hL⟩
    have hd := (model_smooth.differentiable (by simp) (0,z)).hasFDerivAt.comp z
      ((hasFDerivAt_const (𝕜:=ℝ) (0:TableEntries) z).prodMk (hasFDerivAt_id (𝕜:=ℝ) z))
    exact ⟨L,hL.symm ▸ (show DifferentiableAt ℝ (model 0) z from hd.differentiableAt).hasFDerivAt⟩
  rintro ⟨L,hL⟩
  exact ⟨L,hL.fderiv.symm⟩

#print axioms nil_table_flat
#print axioms transition_derivative
#print axioms actual_normals_still
#print axioms nil_regular_iff
end
end StructureCompetition.Physical45.CompensationRoots
