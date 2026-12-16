import MAISO4Competitor
import MAISO4Strong

/-! # A feasible reference in the localized sublevel -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q K : ℝ}

theorem L_zero (hq : 0 ≤ q) (hu : q ≤ 1) (a g b : ℝ) :
    L q a g 0 b = T q a g b := by
  letI := coordinateLaw_probability (s:=1-q) (sub_nonneg.mpr hu) (sub_le_self _ hq)
  simp [L]

theorem single_zero (hq : 0 ≤ q) (hu : q ≤ 1) :
    L q 1 0 0 0 = 0 := by
  letI := coordinateLaw_probability (s:=1-q) (sub_nonneg.mpr hu) (sub_le_self _ hq)
  rw [L_zero hq hu]
  simp [T,R,U_exact zero_lt_one (z:=0) (by norm_num),phi,relu]

theorem standard (hq : 0 ≤ q) (hu : q ≤ 1) :
    L q 1 (-1) 0 0 = q^2/6 := by
  rw [L_zero hq hu,core_exact hq hu zero_lt_one (by norm_num) le_rfl (by norm_num) (by norm_num)]
  norm_num [core,u0,v0,base,J]
  ring

theorem benchmark (h : Reference q K) : 2*ref q ≤ q^2/3 := by
  have ht : NearRow 1 (-1) 0 0 := by
    intro x _
    norm_num [Shell,Prod.le_def]
  have he := pair_strong h ht
  rw [standard h.hq.le (by linarith [h.hu])] at he
  have hq := h.hq
  unfold penalty at he
  linarith only [he,mul_le_mul_of_nonneg_right h.ht (show 0 ≤ q*(1-A q)^2 by positivity),
      mul_nonneg hq.le (sq_nonneg (1-A q)),mul_nonneg hq.le (sq_nonneg (off q 0 0-B q))]

theorem reference_upper (h : Reference q K) (hg : B q ≤ A q) :
    P q 1 ≤ 2*ref q := by
  have hq := h.hq.le
  have hu : q ≤ 1 := by linarith [h.hu]
  have ha := h.bias.trans_le hg
  have he := competitor hq hu ha.le zero_le_one le_rfl (by norm_num) (B q) 0
  simp only [nose,mul_zero,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,mul_one,
    single_zero hq hu,add_zero,L_zero hq hu] at he
  rw [core_exact hq hu ha (by linarith) h.bias.le (by linarith) (by linarith [h.bias])] at he
  exact he

#print axioms benchmark
#print axioms reference_upper

end
end MAIS.O4.Endpoint
