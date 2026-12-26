module

public import MeanPair.Upper
public import ABCCommon.Programs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! MEAN-PAIR. The max of the two ordinary coefficient Euclidean norms for simultaneous readouts. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set Metric
noncomputable section

abbrev Coeff (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

abbrev PairSpace := Coeff 16 × Coeff 12

def asEuclidean (n : ℕ) : Row n ≃L[ℝ] Coeff n := (PiLp.continuousLinearEquiv 2 ℝ _).symm

def encode : Grid ≃L[ℝ] PairSpace := (asEuclidean 16).prodCongr (asEuclidean 12)

def jA (M D : ℝ[X]) := infDist (encode (point M D)) (encode '' jointA)

lemma jointA_nonempty : jointA.Nonempty := by
  have h : Grow 5 (inputs ℝ) := Grow.start.pad (by decide)
  have j : Pair 0 0 := ⟨_,h,(inputs ℝ).zero_mem,(inputs ℝ).zero_mem⟩
  exact ⟨_,0,0,j,by simp,by simp,rfl⟩

lemma transfer {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (e : Y ≃L[ℝ] Z) {S : Set Y} (hs : S.Nonempty)
    (x : Y) :
    infDist (e x) (e '' S) ≤ (‖e.toContinuousLinearMap‖+1)*infDist x S := by
  have hp : 0 < ‖e.toContinuousLinearMap‖+1 := by positivity
  rw [mul_comm,←div_le_iff₀ hp]
  apply (le_infDist hs).mpr
  intro y hy
  rw [div_le_iff₀ hp,mul_comm]
  refine (infDist_le_dist_of_mem (mem_image_of_mem e hy)).trans ?_
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact (e.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

lemma joint_back (x : Grid) : infDist x jointA ≤ (‖encode.symm.toContinuousLinearMap‖+1)*
    infDist (encode x) (encode '' jointA) := by
  have h := transfer encode.symm (jointA_nonempty.image encode) (encode x)
  simpa [Set.image_image] using h

theorem jA_zero (M D : ℝ[X]) : jA M D = 0 ↔ point M D ∈ closure jointA := by
  rw [jA,←mem_closure_iff_infDist_zero (jointA_nonempty.image encode)]
  exact encode.toHomeomorph.image_closure _ ▸ encode.injective.mem_set_image

end
end MultiplicationBudget.MeanPair
