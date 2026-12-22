module

public import Chart34Exact.Rank
public import Chart34Exact.Weights

/-! The 34-weight chart at the original point, with coefficient and parameter neighborhoods. -/

@[expose] public section

namespace MultiplicationBudget.Chart.Exact34
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


theorem close_weights {r : ℝ} (hr : 0<r) {v : R33} (hv : v ∈ Metric.ball (0:R33) r)
    (i : Fin 34) : |param34 v i-(point i:ℝ)|<r := by
  by_cases fixed : i=29
  · subst i
    rw [fixed_weight,show point 29=5 by decide]
    simpa using hr
  obtain ⟨j,rfl⟩ := (active_iff i).mpr fixed
  have near := (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hv) j
  rw [active_weight,add_sub_cancel_left]
  simpa [Real.dist_eq] using near

/-- One may shrink the coefficient ball in response to an arbitrary
positive tolerance on all the original 34 weights. Weight 29 stays fixed. -/
theorem joint_neighborhood (r : ℝ) (hr : 0<r) :
    ∃ ε : ℝ, 0<ε ∧ ∀ u ∈ Metric.ball (coeff34 0) ε,
      ∃ v : R33, coeff34 v=u ∧ (∀ i, |param34 v i-(point i:ℝ)|<r) ∧
        param34 v 29=5 ∧ param34 v 33 ∈ Set.Ioo (4:ℝ) 6 ∧
        (poly34 v).natDegree=32 ∧ Computes (inputs ℝ) 6 (poly34 v) := by
  let V := Metric.ball (0:R33) r
  have him : coeff34 '' V ∈ 𝓝 (coeff34 0) := by
    rw [←Exact34.map_nhds]
    exact Filter.mem_map.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr)
      (fun _ hv => ⟨_,hv,rfl⟩))
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem him centered_neighborhood)
  refine ⟨ε,he,?_⟩
  intro u hu
  obtain ⟨⟨v,hv,rfl⟩,w,hw,_,ht,_,_⟩ := sub hu
  rw [←leading_coordinate,hw] at ht
  have hz : (poly34 v).coeff 32 ≠ 0 := ne_of_gt (lt_trans (by norm_num) ht.1)
  rw [leading_coordinate] at ht
  exact ⟨v,rfl,close_weights hr hv,fixed_weight v,ht,
    le_antisymm (poly34_computed v).2 (le_natDegree_of_ne_zero hz),(poly34_computed v).1⟩

/-- The modular differences, both integer determinant lifts and the
centered exact-degree conclusion for MultiplicationBudget/README.md. -/
theorem manuscript :
    (∀ i : Fin 34, (∃ j, active j=i) ↔ i≠29) ∧
    (∀ i j, 101 ∣ (delta i j).val) ∧ differenceMatrix=sampleJac Mod ∧
    differenceMatrix.det=66 ∧ (evaluationGrid Mod).det=87 ∧
    (∃ d c : ℤ,
      (LinearMap.toMatrix' (fderiv ℝ sampleMap 0).toLinearMap).det = (d:ℝ) ∧
      (LinearMap.toMatrix' (fderiv ℝ coeff34 0).toLinearMap).det = (c:ℝ) ∧
      d=(evaluationGrid ℤ).det*c ∧ (d:Mod)=66 ∧ (c:Mod)=53) ∧
    (LinearMap.toMatrix' (fderiv ℝ coeff34 0).toLinearMap).rank=33 ∧
    coeff34 0 (Fin.last 32)=5 ∧ exactImage ∈ 𝓝 (coeff34 0) :=
  ⟨active_iff,divisible,difference_is_jet,difference_residue,grid_residue,real_residues,
    coefficient_rank,center_leading,centered_neighborhood⟩

end MultiplicationBudget.Chart.Exact34
