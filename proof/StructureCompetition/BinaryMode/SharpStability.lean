module

public import StructureCompetition.BinaryMode.Tilted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Linear order of the squared stability estimate is necessary in rectangular format, at every deficit up to one. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {c s : ℝ}

theorem tilted_row (c s : ℝ) (w : Vec 3) :
    ‖row (tilted c s) w‖^2=w 0^2+w 1^2+(c*w 1+s*w 2)^2+(c*w 0)^2 := by
  let b := (standard 2).tensorProduct (standard 2)
  rw [←b.sum_sq_inner_left,Fintype.sum_prod_type]
  simp only [b,Fin.sum_univ_two,OrthonormalBasis.tensorProduct_apply',row_inner,tilted_inner]
  norm_num [standard_apply]
  ring

theorem tilted_floor (h : c^2+s^2=1) {w : Vec 3} (hw : ‖w‖=1) :
    s^2/2 ≤ ‖row (tilted c s) w‖^2 := by
  have e := three_sq w
  rw [hw,one_pow] at e
  have a : s^2*w 0^2 ≤ 2*w 0^2 := mul_le_mul_of_nonneg_right
    (by linarith only [h,sq_nonneg c]) (sq_nonneg _)
  have b := congrArg (fun z : ℝ => z*w 1^2) h
  have g := congrArg (fun z : ℝ => s^2*z) e
  rw [tilted_row]
  linarith only [a,b,g,sq_nonneg (2*c*w 1+s*w 2),sq_nonneg (c*w 0),sq_nonneg (s*w 1)]

theorem tilted_rank_bound (h : c^2+s^2=1) {U : Tensor 3 2}
    (hr : finrank ℝ (LinearMap.range U.toLinearMap)≤2) :
    s^2/2 ≤ frobenius (tilted c s-U)^2 := by
  obtain ⟨w,hw,ho⟩ := missing_row hr
  rw [frobenius_sq]
  exact (tilted_floor h hw).trans (missing_row_bound _ hw ho)

theorem stability_example (θ : ℝ) :
    let T := tilted (Real.cos θ) (Real.sin θ)
    spectral T=1 ∧ 4-energy T=Real.sin θ^2 ∧
      ∀ U : Tensor 3 2, spectral U=1 → GlobalMinimum U →
        (4-energy T)/2 ≤ frobenius (T-U)^2 := by
  have h : Real.cos θ^2+Real.sin θ^2=1 := by rw [add_comm,Real.sin_sq_add_cos_sq]
  dsimp only
  have e : 4-energy (tilted (Real.cos θ) (Real.sin θ))=Real.sin θ^2 := by
    rw [tilted_energy h,sub_sub_cancel]
  exact ⟨tilted_spectral h,e,fun _ hs hg => by rw [e];exact tilted_rank_bound h (global_rank_two hs hg)⟩

theorem sharp_stability {η : ℝ} (hη : η ∈ Set.Icc (0:ℝ) 1) :
    ∃ T : Tensor 3 2, spectral T=1 ∧ capacity 3 2-energy T=η ∧
      ∀ U : Tensor 3 2, spectral U=1 → GlobalMinimum U → η/2 ≤ frobenius (T-U)^2 := by
  let c := Real.sqrt (1-η)
  let s := Real.sqrt η
  have h : s^2=η := Real.sq_sqrt hη.1
  have e : c^2+s^2=1 := by
    unfold c
    rw [Real.sq_sqrt (sub_nonneg.mpr hη.2),h,sub_add_cancel]
  refine ⟨tilted c s,tilted_spectral e,?_,fun _ hs hg => ?_⟩
  · rw [tilted_energy e,h,capacity,ite_eq_right (by decide)]
    norm_num
  · have q := tilted_rank_bound e (global_rank_two hs hg)
    rwa [h] at q

end
end StructureCompetition.BinaryMode
