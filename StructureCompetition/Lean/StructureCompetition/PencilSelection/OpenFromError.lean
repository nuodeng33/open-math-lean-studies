module

public import StructureCompetition.PencilSelection.FirstException

/-!
# A ball of outputs from an approximate inverse

PENCIL-SELECTION.md §4. Work on the twenty-three selected source
coordinates. No assumption about the center value or invertibility
of the preconditioner is required.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure FirstError (B : FirstVector →ₗ[ℝ] FirstVector) (F : FirstVector → FirstVector) : Prop where
  bound : ∀ x ∈ Metric.closedBall 0 jetRadius, ∀ y ∈ Metric.closedBall 0 jetRadius,
    ‖B (F x)-B (F y)-(x-y)‖ ≤ (1/4)*‖x-y‖

variable {B : FirstVector →ₗ[ℝ] FirstVector} {F : FirstVector → FirstVector} {y : FirstVector}

theorem FirstError.fill (h : FirstError B F) (hy : ‖y‖ ≤ jetRadius/2) :
    ∃ x, B (F x-F 0) = y := by
  let S : Set FirstVector := Metric.closedBall 0 jetRadius
  let T := fun x => x-B (F x-F 0)+y
  have hz : 0 ∈ S := Metric.mem_closedBall_self jetRadius_pos.le
  have hs (x) (hx : x ∈ S) (z) (hz : z ∈ S) : dist (T x) (T z) ≤ 1/4*dist x z := by
    rw [dist_eq_norm,dist_eq_norm]
    unfold T
    rw [add_sub_add_right_eq_sub,sub_sub_sub_comm,map_sub,map_sub,sub_sub_sub_cancel_right,
      norm_sub_rev]
    exact h.bound x hx z hz
  have hm : Set.MapsTo T S S := by
    intro x hx
    have ht : T 0=y := by simp [T]
    apply Metric.mem_closedBall.mpr
    have he := (hs _ hx _ hz).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) (by norm_num))
    refine (dist_triangle _ (T 0) _).trans ?_
    rw [dist_zero_right,ht] at *
    linarith only [he,hy,jetRadius_pos]
  have hc : ContractingWith (⟨1/4,by norm_num⟩ : NNReal) (Set.MapsTo.restrict T _ _ hm) :=
    ⟨by exact_mod_cast (show (1:ℝ)/4 < 1 by norm_num),
      LipschitzWith.of_dist_le_mul (fun a b => hs a a.property b b.property)⟩
  obtain ⟨x,_,he,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hm hc hz (edist_ne_top _ _)
  change x-B (F x-F 0)+y=x at he
  exact ⟨x,add_left_cancel (show (x-B (F x-F 0))+B (F x-F 0)=(x-B (F x-F 0))+y by
    rw [he,sub_add_cancel])⟩

theorem FirstError.injective (h : FirstError B F) : Function.Injective B := by
  rw [LinearMap.injective_iff_surjective]
  intro y
  let t := jetRadius/2/(‖y‖+1)
  have ht : 0<t := by unfold t;have := jetRadius_pos;positivity
  have hs : ‖t • y‖ ≤ jetRadius/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (show ‖y‖ ≤ ‖y‖+1 by linarith) ht.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  obtain ⟨x,he⟩ := h.fill hs
  exact ⟨t⁻¹ • (F x-F 0),by rw [map_smul,he,inv_smul_smul₀ ht.ne']⟩

theorem FirstError.open_range (h : FirstError B F) : Set.range F ∈ 𝓝 (F 0) := by
  have hc : Continuous (fun z => ‖B (z-F 0)‖) :=
    (B.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).norm
  have he : ‖B (F 0-F 0)‖ < jetRadius/2 := by simp [half_pos jetRadius_pos]
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds he)] with z hz
  obtain ⟨x,hx⟩ := h.fill hz.le
  exact ⟨x,sub_left_inj.mp (h.injective hx)⟩

end
end StructureCompetition.PencilSelection
