module

public import MeanPair.Approximants

/-! MEAN-PAIR. Both correcting displacements, and the upper bound of the capped joint distance. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set Metric
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

def deficit (M D : ℝ[X]) := min |resR M D| (max |resB M| |resC M D|)

lemma cost_point (hm : Top 16 M) (hd : Top 12 D) : cost (point M D) = deficit M D := by
  obtain ⟨a,b,c⟩ := point_rows hm hd
  rw [cost,a,b,c,deficit]

lemma correction_distance (n i : ℕ) (p : ℝ[X]) (a : ℝ) :
    dist (vec n p) (vec n (correct p i a)) ≤ |a| := by
  apply (dist_pi_le_iff (abs_nonneg a)).mpr
  intro j
  rw [Real.dist_eq,vec,vec,correct,coeff_sub,sub_sub_cancel,coeff_C_mul,coeff_X_pow]
  split
  · rw [mul_one]
  simp

lemma distance_joint {x y : Grid} (h : y ∈ closure jointA) :
    infDist x jointA ≤ dist x y := by
  rw [←infDist_closure]
  exact infDist_le_dist_of_mem h

lemma upper_distance (hm : Centered 16 M) (hd : Centered 12 D) :
    infDist (point M D) jointA ≤ 2 * deficit M D := by
  have hm₁ := correct_center hm (i := 11) (by decide) (resR M D)
  have hr := (resR_iff hm₁.toTop hd.toTop).mpr (correct_first hm.toTop hd.toTop)
  have h₁ := route_subset 12 4 (first_attained hm₁ hd hr)
  have hm₂ := correct_center hm (i := 7) (by decide) (2*resB M)
  have hd₂ := correct_center hd (i := 7) (by decide) (resC M D)
  have hc := (resBC_iff hm₂.toTop hd₂.toTop).mpr (correct_second hm.toTop hd.toTop)
  have h₂ := route_subset 8 8 (second_attained hm₂ hd₂ hc)
  rw [deficit,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply le_min
  · refine (distance_joint h₁).trans ?_
    rw [point,point,Prod.dist_eq,dist_self]
    exact max_le ((correction_distance ..).trans (by linarith [abs_nonneg (resR M D)]))
      (by positivity)
  refine (distance_joint h₂).trans ?_
  rw [point,point,Prod.dist_eq]
  apply max_le
  · have e := correction_distance 16 7 M (2*resB M)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at e
    exact e.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
  exact (correction_distance ..).trans (by
    linarith [abs_nonneg (resC M D),le_max_right |resB M| |resC M D|])

end
end MultiplicationBudget.MeanPair
