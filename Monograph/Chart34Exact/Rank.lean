module

public import Chart34Exact.Derivative
public import Chart34Exact.Displacement
public import Chart34Exact.Sample
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! The evaluation and coefficient determinants belong to different ordered coordinate systems. -/

@[expose] public section

namespace MultiplicationBudget.Chart.Exact34
open Polynomial Filter Topology
open scoped Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000


theorem difference_residue : differenceMatrix.det = 66 := by
  rw [difference_is_jet,sampled]

theorem sample_residue : ((sampleJac ℤ).det:Mod) = 66 := by
  have h := congrArg Matrix.det (sampleJac_map (Int.castRingHom Mod))
  rw [← RingHom.map_det,sampled] at h
  exact h

theorem coefficient_residue : (integralJac.det:Mod) = 53 := by
  have inv : (36:Mod)*87=1 := by decide +kernel
  calc
    _ = 36*(87*(integralJac.det:Mod)) := by rw [←mul_assoc,inv,one_mul]
    _ = 53 := by rw [coefficient_factor,sampled]; decide +kernel

theorem real_nonzero :
    (LinearMap.toMatrix' (fderiv ℝ coeff34 0).toLinearMap).det ≠ 0 := by
  have nz : integralJac.det ≠ 0 := by
    intro he
    have h := coefficient_residue
    rw [he,Int.cast_zero] at h
    exact (by decide +kernel : (0:Mod)≠53) h
  rw [real_det]
  exact_mod_cast nz

theorem coefficient_rank :
    (LinearMap.toMatrix' (fderiv ℝ coeff34 0).toLinearMap).rank = 33 := by
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr real_nonzero))]
  exact Fintype.card_fin 33

/-- Arbitrarily small input neighborhoods already suffice. -/
theorem map_nhds : Filter.map coeff34 (𝓝 0) = 𝓝 (coeff34 0) := by
  let D := fderiv ℝ coeff34 0
  have hn : D.toLinearMap.det ≠ 0 := by
    rw [←LinearMap.det_toMatrix']
    exact real_nonzero
  have hs : Function.Surjective D := by
    intro y
    obtain ⟨v,hv⟩ := (D.toContinuousLinearEquivOfDetNeZero hn).surjective y
    exact ⟨v,(D.toContinuousLinearEquivOfDetNeZero_apply hn v) ▸ hv⟩
  exact sample_derivative_factor.1.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)

theorem real_residues :
    ∃ d c : ℤ,
      (LinearMap.toMatrix' (fderiv ℝ sampleMap 0).toLinearMap).det = (d:ℝ) ∧
      (LinearMap.toMatrix' (fderiv ℝ coeff34 0).toLinearMap).det = (c:ℝ) ∧
      d = (evaluationGrid ℤ).det*c ∧ (d:Mod)=66 ∧ (c:Mod)=53 := by
  exact ⟨(sampleJac ℤ).det,integralJac.det,sampled_real_det,real_det,
    by rw [←sample_over_integers,Matrix.det_mul],sample_residue,coefficient_residue⟩

end MultiplicationBudget.Chart.Exact34
