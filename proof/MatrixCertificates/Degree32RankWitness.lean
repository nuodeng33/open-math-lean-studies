module

public import MatrixCertificates.MultiplicationRank32Open
public import MatrixCertificates.MultiplicationChartDiscard
public import Mathlib.LinearAlgebra.Matrix.Rank
import all MatrixCertificates.MultiplicationRank32Coefficients
import all MatrixCertificates.MultiplicationRank32Model

/-! Recover the rank of the actual 33-variable coefficient derivative
from the three certified sampled Jacobians, and keep the leading coefficient
nonzero on a nonempty open subset of each image. -/

public section

namespace MultiplicationBudget.Rank32
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
open Chart Polynomial Filter Topology

theorem sampled_rank (s : Shape) : (jac s ℝ).rank = 33 := by
  have hu : IsUnit (jac s (ZMod 101)).det := by
    cases s
    · exact C16.unit
    · exact C20.unit
    · exact C24.unit
  have hn := lift_det (ι := Fin 33) (jac s ℤ) _ _
    (jac_map s (Int.castRingHom ℝ)) (jac_map s (Int.castRingHom (ZMod 101))) hu
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))]
  exact Fintype.card_fin 33

/-- All 33 monomial coefficients, including the leading one, vary independently
at the selected base point. The other two real weights are kept fixed. -/
theorem coefficient_derivative_rank (s : Shape) :
    (LinearMap.toMatrix' (fderiv ℝ (coordinates s) 0).toLinearMap).rank = 33 := by
  have hgrid : Function.Injective grid.mulVecLin := grid_inj
  let e : R33 ≃L[ℝ] R33 :=
    (LinearEquiv.ofBijective grid.mulVecLin
      ⟨hgrid, LinearMap.injective_iff_surjective.mp hgrid⟩).toContinuousLinearEquiv
  have sample (v : R33) : e (coordinates s v) = samples s v := sample_linear s v
  have back : (fun v => e.symm (samples s v)) = coordinates s := by
    funext v
    rw [← sample, e.symm_apply_apply]
  have hd : HasStrictFDerivAt (samples s) (germD (out s)) 0 :=
    hasStrictFDerivAt_pi'.mpr fun i => (out s i).ok
  have dc := e.symm.hasStrictFDerivAt.comp 0 hd
  rw [back] at dc
  let D := fderiv ℝ (coordinates s) 0
  have he : e.toLinearEquiv.toLinearMap.comp D.toLinearMap = (germD (out s)).toLinearMap := by
    apply LinearMap.ext
    intro v
    unfold D
    rw [dc.hasFDerivAt.fderiv]
    exact e.apply_symm_apply (germD (out s) v)
  have le := Matrix.rank_mul_le_right (LinearMap.toMatrix' e.toLinearEquiv.toLinearMap)
    (LinearMap.toMatrix' D.toLinearMap)
  rw [← LinearMap.toMatrix'_comp, he, sample_jac, sampled_rank] at le
  exact le_antisymm ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _)) le

/-- The open set consists entirely of genuine degree-32 outputs of this
particular family. No assertion of density is used. -/
theorem exact_degree_open_image (s : Shape) :
    ∃ U : Set R33, IsOpen U ∧ U.Nonempty ∧ ∀ v ∈ U, ∃ w : R33,
      coordinates s w = v ∧ (output s w).natDegree = 32 ∧
      Computes (inputs ℝ) 6 (output s w) := by
  obtain ⟨U, sub, op, center⟩ := mem_nhds_iff.mp (all_coefficient_images_open s)
  let V : Set R33 := {v | v (Fin.last 32) ≠ 0}
  have ov : IsOpen V := isOpen_ne_fun (continuous_apply (Fin.last 32)) continuous_const
  refine ⟨U ∩ V, op.inter ov, ?_, ?_⟩
  · by_contra hn
    apply MvPolynomial.X_ne_zero (R := ℝ) (Fin.last 32)
    apply Dimension.zero_of_vanish_on_open _ op ⟨_, center⟩
    intro v hv
    rw [MvPolynomial.eval_X]
    by_contra hi
    exact hn ⟨v, hv, hi⟩
  · rintro v ⟨hv, hl⟩
    obtain ⟨w, rfl⟩ := sub hv
    exact ⟨w, rfl, le_antisymm (output_deg s w) (le_natDegree_of_ne_zero hl),
      output_computes s w⟩

end MultiplicationBudget.Rank32
