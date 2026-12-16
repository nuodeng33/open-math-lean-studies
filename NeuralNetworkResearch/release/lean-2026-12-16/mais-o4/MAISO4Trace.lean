import MAISO4Active
import MAISO4MatrixStress

/-! # Strict stress trace via simultaneous quadratic dilation -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



theorem dilate (W : Net n m) (b : X m) (t : ℝ) (i : Fin m) (x : X m) :
    score ((1+t) • W) ((1+t)^2 • b) i x =
      score W b i x + t*(2*score W b i x) + t^2*score W b i x := by
  have he : (( (1+t) • W).transpose * ((1+t) • W)) = (1+t)^2 • (W.transpose * W) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,smul_smul,pow_two]
  unfold score affineRow
  rw [he]
  simp only [Pi.smul_apply,Matrix.smul_apply, smul_eq_mul,mul_assoc,←Finset.mul_sum]
  ring

theorem live_first (W : Net n m) (b : X m) (i : Fin m) (hS : 0 ≤ S) (hu : S ≤ 1) :
    first S W b i (fun x => 2*score W b i x) =
      2*(live S W b i + stress S W b i i) := by
  have he (x : X m) : residue W b i x * (2 * score W b i x) =
      2 * ((residue W b i x)^2 + residue W b i x * x i) := by
    unfold residue
    rw [active_sq]
    ring
  unfold first
  simp_rw [he]
  rw [integral_const_mul,integral_add (live_int W b i hS hu)
    (residue_times hS hu W b i (continuous_apply i))]
  rfl

theorem stress_trace {W : Net n m} {b : X m} (hS : 0 ≤ S) (hu : S ≤ 1)
    (h : optimum S 1 W b) : (stress S W b).trace = -liveLoss S W b := by
  have hs : ∑ i, first S W b i (fun x => 2*score W b i x) = 0 := by
    refine stationary (e := score W b) hS hu h
      (fun i => continuous_const.mul (score_cont W b i)) (score_cont W b) fun t =>
      ⟨(1+t) • W,(1+t)^2 • b,dilate W b t⟩
  simp only [live_first W b _ hS hu, ← Finset.mul_sum, Finset.sum_add_distrib] at hs
  change (∑ i, stress S W b i i) = -(∑ i, live S W b i)
  linarith

theorem stress_negative {W : Net n m} {b : X m} (hm : n < m) (hS : 0 ≤ S) (hu : S < 1)
    (h : optimum S 1 W b) : (stress S W b).trace < 0 := by
  rw [stress_trace hS hu.le h]
  exact neg_neg_of_pos (live_positive hm hS hu h)

#print axioms stress_trace
#print axioms stress_negative

end
end MAIS.O4.Rank
