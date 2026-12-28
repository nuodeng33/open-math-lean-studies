module
public import Ch6Upper.Plane56AxisNormalize
public import Ch6Upper.Plane56MetricRows

@[expose] public section

/-! Uniform estimates near a bounded centered monic target. The same
constant controls every one of the reduced rows. -/
namespace Ch6Upper.Plane56.Dominant
open Polynomial StructureCompetition.IsolatedGaps MultiplicationBudget.DropUnion
open MF25.ChapterSix.HistoryJets Ch6Upper.Plane56.Axis Ch6Upper.Plane56.MeasureRows
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000

def rowCost (M : ℝ) := 2 * (M+1)

lemma rowCost_pos {M : ℝ} (h : 0 ≤ M) : 0 < rowCost M := by
  unfold rowCost
  positivity

structure Family (x : BoundarySpace) (M : ℝ) : Prop where
  bounded : ∀ i, |x i| ≤ M
  head : x 56 = 1
  next : x 55 = 0

variable {x y : BoundarySpace} {M : ℝ}

lemma delta_bound (x y : BoundarySpace) (i : Fin 57) :
    |x i-y i| ≤ dist x y := by
  rw [←Real.dist_eq]
  exact PiLp.dist_apply_le x y i

lemma Family.nonneg (h : Family x M) : 0 ≤ M :=
  (abs_nonneg _).trans (h.bounded 56)

lemma Family.near_pos (h : Family x M) (hd : dist x y ≤ 1/2) : 1/2 ≤ y 56 := by
  have ht := (abs_le.mp ((delta_bound x y 56).trans hd)).2
  rw [h.head] at ht
  linarith

lemma Family.shift_le (h : Family x M) (hd : dist x y ≤ 1/2) :
    |offset y 1| ≤ dist x y := by
  have hy : 0 < y 56 := lt_of_lt_of_le (by norm_num) (h.near_pos hd)
  have ht : |y 55| ≤ dist x y := by
    simpa only [h.next,zero_sub,abs_neg] using delta_bound x y 55
  have hb : 1 ≤ y 56 * 56 := by linarith only [h.near_pos hd]
  have e : offset y 1 = -(y 55 / (y 56 * 56)) := by
    rw [offset,scaledRows,one_pow,mul_one,neg_div,div_div]
  rw [e,abs_neg,abs_div,abs_of_pos (by positivity : 0 < y 56 * 56)]
  exact (div_le_self (abs_nonneg _) hb).trans ht

lemma Family.normal_bound (h : Family x M) (hd : dist x y ≤ 1/2) (i : Fin 57) :
    |scaledRows y 1 i| ≤ rowCost M := by
  have hp := h.near_pos hd
  have hy : 0 < y 56 := lt_of_lt_of_le (by norm_num) hp
  have t : |y i| ≤ M + 1 := by
    have a := abs_sub_le (y i) (x i) 0
    rw [sub_zero,sub_zero,abs_sub_comm (y i)] at a
    linarith only [a,h.bounded i,delta_bound x y i,hd]
  rw [scaledRows,one_pow,mul_one,abs_div,abs_of_pos hy,div_le_iff₀ hy]
  exact t.trans ((show M+1 = rowCost M * (1/2) by unfold rowCost; ring).trans_le
    (mul_le_mul_of_nonneg_left hp (rowCost_pos h.nonneg).le))

lemma Family.normal_error (h : Family x M) (hd : dist x y ≤ 1/2) (i : Fin 57) :
    |x i - scaledRows y 1 i| ≤ rowCost M * dist x y := by
  have hp := h.near_pos hd
  have hy : 0 < y 56 := lt_of_lt_of_le (by norm_num) hp
  have hh : |y 56 - 1| ≤ dist x y := by
    rw [abs_sub_comm,←h.head]
    exact delta_bound _ _ _
  have e : x i - scaledRows y 1 i = ((x i-y i) + x i * (y 56-1)) / y 56 := by
    rw [scaledRows,one_pow,mul_one]
    field_simp
    ring
  have hr := mul_le_mul (h.bounded i) hh (abs_nonneg _) h.nonneg
  rw [e,abs_div,abs_of_pos hy,div_le_iff₀ hy]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (delta_bound x y i) hr).trans ?_
  have hc : 0 ≤ rowCost M * dist x y := mul_nonneg (rowCost_pos h.nonneg).le dist_nonneg
  exact (show dist x y + M * dist x y = rowCost M * dist x y * (1/2) by
    unfold rowCost; ring).trans_le (mul_le_mul_of_nonneg_left hp hc)

def projectionCost (M : ℝ) := 9 * (rowCost M + shiftCost * rowCost M)

theorem Family.project_near (h : Family x M) (hd : dist x y ≤ 1/2) :
    dist (project (make (avoidDecode x))) (project (straight y 1)) ≤
      projectionCost M * dist x y := by
  let q := make (scaledRows y 1)
  have hp := rowCost_pos h.nonneg
  have hc := shiftCost_pos
  have qe (i : Fin 57) : q.coeff i.val = scaledRows y 1 i := make_get _ i
  have cb (i : Fin 57) : |q.coeff i.val| ≤ rowCost M := by rw [qe]; exact h.normal_bound hd i
  have cap : q.natDegree ≤ 56 := make_height _
  have ht := h.shift_le hd
  rw [projectionCost,mul_assoc]
  apply proj_bound (by positivity)
  intro j _ hj
  let i : Fin 57 := ⟨j,by omega⟩
  have ha : |(make (avoidDecode x)).coeff j - q.coeff j| ≤ rowCost M * dist x y := by
    have h1 : (make (avoidDecode x)).coeff j = x i := make_get _ i
    rw [h1,show q.coeff j = scaledRows y 1 i from qe i]
    exact h.normal_error hd i
  have hb : |q.coeff j - (straight y 1).coeff j| ≤ shiftCost * rowCost M * dist x y := by
    rw [abs_sub_comm]
    exact (change_bound cap (ht.trans (hd.trans (by norm_num))) hp.le cb j).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add ha hb)

#print axioms Family.shift_le
#print axioms Family.normal_error
#print axioms Family.project_near
end
end Ch6Upper.Plane56.Dominant
