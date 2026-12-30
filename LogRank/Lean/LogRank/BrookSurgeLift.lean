module

public import LogRank.BrookSurgeDegree
public import LogRank.BrookSurgeTreat

/-! The second exponential and the inverse differential with a common spectator. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] {d k m n : ℕ}

namespace SourceProof
variable {p F : FieldOf I} {M : Matrix I (I × I) ℝ} {w v β : I → ℝ} {r : ℝ}

omit [Fintype I] in
theorem nozzle_le (hv : ∀ i, 1/2 ≤ v i) (hr : 0 < r) (i : I) :
    (nozzle r v i)^2 ≤ (2/r)^2 := by
  have hp : 0 < v i := lt_of_lt_of_le (by norm_num) (hv i)
  apply pow_le_pow_left₀ (by unfold nozzle; positivity)
  rw [nozzle, ← one_div, div_le_div_iff₀ (by positivity) hr]
  nlinarith only [mul_le_mul_of_nonneg_left (hv i) hr.le]

omit [Fintype I] in
theorem inverse_le (hv : ∀ i, 1/2 ≤ v i) (i : I) : (v i)⁻¹ ^ 2 ≤ 4 := by
  have hp : 0 < v i := lt_of_lt_of_le (by norm_num) (hv i)
  have h : (v i)⁻¹ ≤ 2 := (inv_le_comm₀ hp (by norm_num)).mpr (by
    simpa only [one_div] using hv i)
  exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by norm_num)

theorem joint_start (hp : Within k p) (hf : Within m F) (hk : k+m ≤ d)
    (hv : ∀ i, 1/2 ≤ v i) :
    joint d (start v⁻¹ p) F ≤ 4 * ((d:ℝ) * sqMean d (p*F)) := by
  refine (joint_scaled (inverse_le hv) d (fun i => part i p) F).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (grad_mul_le hp hf hk).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega : k ≤ d)) (sqMean_nn _))

theorem joint_lift (hp : Within k p) (hf : Within m F) (hk : k+m ≤ d)
    (hr : 1024 * (d:ℝ) ≤ r^2) (hrp : 0 < r)
    (hm : Cost M 16) (hv : ∀ i, 1/2 ≤ v i) :
    joint d (liftSeries M d r v p) F ≤ 16 * (d:ℝ) * sqMean d (p*F) := by
  refine (joint_lift_sum (degree_start hp v⁻¹) hf (by omega : (k-1)+m ≤ d)
    hr hrp (nozzle_le hv hrp) hm).trans ?_
  exact (mul_le_mul_of_nonneg_left (joint_start hp hf hk hv) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by ring)

theorem joint_prod (d : ℕ) (A : J × H → FieldOf I) (F : FieldOf I) :
    joint d A F = ∑ j, joint d (fun i => A (j,i)) F := by
  rw [joint, vsq, Fintype.sum_prod_type]
  rfl

theorem joint_composed {U : I → FieldOf I} (hu : ∀ i, Within k (U i))
    (hf : Within m F) (hk : k+m ≤ d) (hr : 1024 * (d:ℝ) ≤ r^2) (hrp : 0 < r)
    (hm : Cost M 16) (hv : ∀ i, 1/2 ≤ v i) :
    joint d (fun o => ∑ i, ∑ j, (M o (i,j):ℂ) • liftSeries M d r v (U i) j) F ≤
      256 * (d:ℝ) * joint d U F := by
  let P (z : I × I) := liftSeries M d r v (U z.1) z.2
  have h := joint_matrix hm d P F
  simp only [Fintype.sum_prod_type, P] at h
  refine h.trans ?_
  have hc : joint d P F ≤ 16 * (d:ℝ) * joint d U F := by
    rw [joint_prod]
    conv => rhs; rw [joint, vsq, mul_sum]
    refine sum_le_sum fun i _ => ?_
    dsimp only [P]
    exact joint_lift (hu i) hf hk hr hrp hm hv
  exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)

end SourceProof

end LogRank.Square.Fast.Brook
