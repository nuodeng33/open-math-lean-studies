import MAISO4Rows

/-! # Exact primitives for positive-part powers
Every nonzero slope, of either sign, including ties at cube vertices. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}


open scoped Interval

theorem trunc_primitive (p : ℕ) (hp : 0 < p) (a : ℝ) :
    (∫ t in 0..a, (relu t)^p) = (relu a)^(p+1) / (p+1:ℝ) := by
  rcases le_total 0 a with ha|ha
  · have he : (∫ t in 0..a, (relu t)^p) = ∫ t in 0..a, t^p := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ha] at ht
      rw [relu,max_eq_right ht.1]
    rw [he,integral_pow,relu,max_eq_right ha]
    simp
  · rw [intervalIntegral.integral_symm]
    have he : (∫ t in a..0, (relu t)^p) = ∫ _t in a..0, (0:ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le ha] at ht
      rw [relu,max_eq_left ht.2, zero_pow hp.ne']
    rw [he,relu,max_eq_left ha]
    simp

theorem trunc_endpoints (p : ℕ) (hp : 0 < p) (a b : ℝ) :
    (∫ t in a..b, (relu t)^p) = ((relu b)^(p+1)-(relu a)^(p+1)) / (p+1:ℝ) := by
  have hc : Continuous (fun t : ℝ => (relu t)^p) := by unfold relu; fun_prop
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable (μ := volume) a b)
  simp only [trunc_primitive p hp] at he
  rw [sub_div]
  linarith

theorem trunc_uniform (p : ℕ) (hp : 0 < p) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (∫ t, (relu (a*t+b))^p ∂coordinateLaw 0) =
      ((relu (a+b))^(p+1)-(relu b)^(p+1)) / (((p:ℝ)+1)*a) := by
  rw [integral_coordinateLaw le_rfl zero_le_one (by unfold relu; fun_prop)]
  rw [intervalIntegral.integral_comp_mul_add (fun x => (relu x)^p) ha b]
  simp only [zero_mul, mul_zero, mul_one, zero_add, sub_zero, one_mul, smul_eq_mul]
  rw [trunc_endpoints p hp]
  field_simp

def topMoment (m p : ℕ) := ∫ y, (relu ((∑ j, y j) + 1 - (m:ℝ)))^p ∂inputLaw m 0

theorem topMoment_step (m p : ℕ) (hp : 0 < p) :
    topMoment (m+1) p = topMoment m (p+1) / (p+1 : ℝ) := by
  unfold topMoment
  rw [integral_split_coord le_rfl zero_le_one 0 (by unfold relu; fun_prop),← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [inputLaw_ae_unit m (le_refl (0:ℝ)) zero_le_one] with y hy
  have hs : (∑ j, y j) ≤ (m:ℝ) :=
    (Finset.sum_le_sum (s := Finset.univ) (fun j _ => show y j ≤ 1 from hy.2 j)).trans_eq (by simp)
  have he (t : ℝ) :
      (∑ j, (Fin.insertNth (α := fun _ : Fin (m+1) => ℝ) 0 t y) j) + 1 - ((m+1:ℕ):ℝ) =
        1*t + ((∑ j, y j) - (m:ℝ)) := by
    rw [Fin.insertNth_zero',Fin.sum_univ_succ]
    simp
    ring
  simp only [he]
  rw [trunc_uniform p hp one_ne_zero, mul_one,
    show 1 + ((∑ j, y j) - (m:ℝ)) = (∑ j, y j) + 1 - (m:ℝ) by ring]
  simp [relu,max_eq_left (sub_nonpos.mpr hs)]

theorem topMoment_three : topMoment 3 3 = 1/120 := by
  rw [topMoment_step 2 3 (by decide),topMoment_step 1 4 (by decide),topMoment_step 0 5 (by decide)]
  letI := inputLaw_probability 0 (le_refl (0:ℝ)) zero_le_one
  norm_num [topMoment,relu]

#print axioms trunc_uniform
#print axioms topMoment_three

end
end MAIS.O4.Rank
