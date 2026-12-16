import MAISO4Truncated

/-! # Exact clipping correction in the four-feature trial -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



theorem own_saving (d t : ℝ) :
    clippingSaving t ((3/4)*t+d) =
      (-5/3) * (relu ((-3/4)*t + -d))^2 + (-8*d/3)*(relu ((-3/4)*t + -d))^1 := by
  unfold clippingSaving relu
  rcases le_total 0 (3/4*t+d) with h|h
  · rw [max_eq_right h,max_eq_left (by linarith : -3/4*t + -d ≤ 0)]
    ring
  · rw [max_eq_left h,max_eq_right (by linarith : 0 ≤ -3/4*t + -d)]
    ring

theorem own_saving_integral (d : ℝ) (hd : -3/4 ≤ d) :
    (∫ t, clippingSaving t ((3/4)*t+d) ∂coordinateLaw 0) = 28/27 * (relu (-d))^3 := by
  simp_rw [own_saving]
  rw [integral_add (coordinate_integrable _ (by unfold relu; fun_prop))
    (coordinate_integrable _ (by unfold relu; fun_prop)),
    integral_const_mul,integral_const_mul,trunc_uniform 2 (by decide) (by norm_num) _,
    trunc_uniform 1 (by decide) (by norm_num) _]
  have he : relu (-3/4 + -d) = 0 := max_eq_left (by linarith)
  rw [he]
  unfold relu
  rcases le_total 0 (-d) with h|h
  · rw [max_eq_right h]; push_cast; ring
  · rw [max_eq_left h]; push_cast; ring

def intercept (y : X 3) := 1/2 - (∑ j, y j)/4

theorem third_moment :
    (∫ y, (relu (-intercept y))^3 ∂inputLaw 3 0) = 1/7680 := by
  have he (y : X 3) : (relu (-intercept y))^3 =
      (relu ((∑ j, y j) + 1 - ((3:ℕ):ℝ)))^3 / 64 := by
    unfold intercept relu
    norm_num
    rcases le_total (∑ j, y j) 2 with h|h
    · rw [max_eq_left (by linarith),max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith),max_eq_right (by linarith)]; ring
  simp_rw [he]
  rw [integral_div]
  change topMoment 3 3 / 64 = _
  rw [topMoment_three]
  norm_num

theorem pred4 (i : Fin 4) (t : ℝ) (y : X 3) :
    simplexPrediction (n := 3) 0 i (Fin.insertNth i t y) = 3/4*t + intercept y := by
  let x : X 4 := Fin.insertNth i t y
  have hx : ∑ k ∈ Finset.univ.erase i, x k = ∑ k, y k := by
    have he := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    rw [Fin.sum_univ_succAbove x i] at he
    exact add_left_cancel (by simpa only [x, Fin.insertNth_apply_succAbove] using he)
  change simplexPrediction 0 i x = _
  rw [simplexPrediction,hx,show x i = t from Fin.insertNth_apply_same _ _ _]
  unfold intercept
  push_cast
  ring

theorem integral_saving4 (i : Fin 4) :
    (∫ x, clippingSaving (x i) (simplexPrediction (n := 3) 0 i x) ∂inputLaw 4 0)
      = 28/27 * (1/7680) := by
  have hc : Continuous (fun x : X 4 => clippingSaving (x i) (simplexPrediction (n := 3) 0 i x)) :=
    by unfold clippingSaving simplexPrediction relu; fun_prop
  rw [integral_split_coord le_rfl zero_le_one i hc, ← third_moment, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [inputLaw_ae_unit 3 (le_refl (0:ℝ)) zero_le_one] with y hy
  simp only [Fin.insertNth_apply_same,pred4]
  apply own_saving_integral
  have hy' : (∑ i, y i) ≤ 3 :=
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => show y i ≤ 1 from hy.2 i)).trans_eq (by simp)
  unfold intercept
  linarith

#print axioms own_saving_integral
#print axioms third_moment
#print axioms integral_saving4

end
end MAIS.O4.Rank
