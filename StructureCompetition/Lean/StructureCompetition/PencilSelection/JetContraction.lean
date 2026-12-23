module

public import StructureCompetition.PencilSelection.JetCertificate

/-!
# Newton iteration on the closed coefficient box

ONE-DIRECTION.md §1. The correction map is a contraction into the
open box for every right-hand side of norm at most half the box
radius. This also gives surjectivity of the preconditioner.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def jetStep (B : SeedVector →ₗ[ℝ] SeedVector) (F : SeedVector → SeedVector)
    (w x : SeedVector) := x - B (F x) + w

variable {p x y : SeedVector} {B : SeedVector →ₗ[ℝ] SeedVector}
  {F : SeedVector → SeedVector}

theorem SeedSystem.shrink (h : SeedSystem p B F) (w : SeedVector)
    (hx : x ∈ jetBox p) (hy : y ∈ jetBox p) :
    dist (jetStep B F w x) (jetStep B F w y) ≤ (1/4)*dist x y := by
  rw [dist_eq_norm,dist_eq_norm,jetStep,jetStep,add_sub_add_right_eq_sub,
    sub_sub_sub_comm,norm_sub_rev]
  exact h.error _ hx _ hy

theorem SeedSystem.inside (h : SeedSystem p B F) (hw : ‖y‖ ≤ jetRadius/2)
    (hx : x ∈ jetBox p) : jetStep B F y x ∈ Metric.ball p jetRadius := by
  have hp : dist (jetStep B F y p) p ≤ 1/2^160+jetRadius/2 := by
    rw [dist_eq_norm,jetStep,show p-B (F p)+y-p = y-B (F p) by module]
    exact (norm_sub_le ..).trans ((add_le_add hw h.small).trans_eq (add_comm ..))
  have hs := (h.shrink y hx (box_center p)).trans
    (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) (by norm_num))
  refine Metric.mem_ball.mpr ((dist_triangle _ _ _).trans_lt
    ((add_le_add hs hp).trans_lt ?_))
  norm_num [jetRadius]

theorem SeedSystem.preimage (h : SeedSystem p B F) (hy : ‖y‖ ≤ jetRadius/2) :
    ∃ x ∈ Metric.ball p jetRadius, B (F x) = y := by
  have hf : Set.MapsTo (jetStep B F y) (jetBox p) (jetBox p) :=
    fun _ hx => Metric.ball_subset_closedBall (h.inside hy hx)
  have hc : ContractingWith (⟨1/4,by norm_num⟩ : NNReal)
      (Set.MapsTo.restrict (jetStep B F y) _ _ hf) :=
    ⟨by exact_mod_cast (show (1:ℝ)/4 < 1 by norm_num),
      LipschitzWith.of_dist_le_mul (fun a b => h.shrink y a.property b.property)⟩
  obtain ⟨x,hx,he,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hf hc (box_center p) (edist_ne_top _ _)
  have ht := h.inside hy hx
  rw [show jetStep B F y x=x from he] at ht
  refine ⟨x,ht,?_⟩
  change x-B (F x)+y=x at he
  exact add_left_cancel (show (x-B (F x))+B (F x)=(x-B (F x))+y by rw [he,sub_add_cancel])

theorem SeedSystem.injective (h : SeedSystem p B F) : Function.Injective B := by
  rw [LinearMap.injective_iff_surjective]
  intro y
  let t := jetRadius/2/(‖y‖+1)
  have ht : 0<t := by unfold t; have := jetRadius_pos;positivity
  have hs : ‖t • y‖ ≤ jetRadius/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (show ‖y‖ ≤ ‖y‖+1 by linarith) ht.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  obtain ⟨x,_,he⟩ := h.preimage hs
  exact ⟨t⁻¹ • F x,by rw [map_smul,he,inv_smul_smul₀ ht.ne']⟩

end
end StructureCompetition.PencilSelection
