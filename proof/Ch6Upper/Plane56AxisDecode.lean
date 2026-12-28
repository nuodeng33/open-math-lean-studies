module
public import Ch6Upper.Plane56AxisNormalize
public import Ch6Upper.Plane56RestoreRows
public import Ch6Upper.Plane56MetricRows

@[expose] public section

/-! Pull reduced approximants back to ordinary coefficients. Only the
observed rows are amplified. Restoring the three free rows after the
substitution saves three powers of the dilation. -/
namespace Ch6Upper.Plane56.Axis
open Polynomial StructureCompetition.IsolatedGaps StructureCompetition.PencilSelection
open MF25.ChapterSix.UpperComplete Ch6Upper.Plane56.ThinError MultiplicationBudget.DropUnion
open MF25.ChapterSix.HistoryJets MF25.ChapterSix.Quartic Ch6Upper.Plane56.MeasureRows Metric
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000

theorem undo_exact {x : BoundarySpace} (h : x 56 ≠ 0) {s : ℝ} (hs : 0 < s)
    (i : Fin 57) :
    (unscale x s (offset x s) (straight x s)).coeff i.val = x i := by
  rw [unscale_coeff,straight_undo,make_get,scaledRows,mul_assoc (x i/x 56),← pow_add,
      show 56-i.val+i.val = 56 by omega]
  field_simp [h,hs.ne']

theorem top_unscale {x : BoundarySpace} {s : ℝ} (hs : 0 < s)
    {q : ℝ[X]} (dq : q.natDegree ≤ 56) (hq : normalized q) :
    (unscale x s (offset x s) q).coeff 56 = x 56 := by
  rw [unscale_coeff,(taylor_heads dq _).1,hq.1,one_mul]
  exact div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')

def loss (x : BoundarySpace) (s : ℝ) : ℝ :=
  |x 56| / s^53 * shiftCost

lemma loss_pos {x : BoundarySpace} (h : x 56 ≠ 0) {s : ℝ} (hs : 0 < s) :
    0 < loss x s :=
  mul_pos (div_pos (abs_pos.mpr h) (pow_pos hs _)) shiftCost_pos

theorem observed_cost {x : BoundarySpace} (h : x 56 ≠ 0) {s : ℝ}
    (hs : 0 < s) (h1 : s ≤ 1) (ha : |offset x s| ≤ 1)
    {q : ℝ[X]} (dq : q.natDegree ≤ 56) (hq : normalized q) (i : Fin 57) (hi : 3 ≤ i.val) :
    |x i - (unscale x s (offset x s) q).coeff i.val| ≤
      loss x s * dist (project (straight x s)) (project q) := by
  let p := straight x s
  let e := dist (project p) (project q)
  let a := offset x s
  have he : 0 ≤ e := dist_nonneg
  have dp : p.natDegree ≤ 56 := straight_cap x s
  have hrow : ∀ k : Fin 57, i.val ≤ k.val → |(p-q).coeff k.val| ≤ e := by
    intro k hki
    rw [coeff_sub]
    exact row_of_normalized (straight_head h s) hq k (hi.trans hki)
  have dt : (p-q).natDegree ≤ 56 :=
    (natDegree_sub_le ..).trans (max_le dp dq)
  have hc := translate_bound dt (a:=-a) (by rw [abs_neg]; exact ha) he _ hrow
  rw [map_sub,coeff_sub] at hc
  have hh : |x 56|/s^56 * s^3 = |x 56|/s^53 := by
    rw [show s^56 = s^53 * s^3 from pow_add s 53 3]
    field_simp [hs.ne']
  conv_lhs => arg 1; lhs; rw [←undo_exact h hs i]
  rw [unscale_coeff,unscale_coeff,←mul_sub,←sub_mul,abs_mul,abs_div,abs_mul,abs_pow,abs_pow,
    abs_of_pos hs]
  change |x 56| / s^56 * (|(taylor (-a) p).coeff i.val - (taylor (-a) q).coeff i.val| *
    s^i.val) ≤ loss x s * e
  calc
    _ ≤ |x 56| / s^56 * (shiftCost * e * s^3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hc (pow_le_pow_of_le_one hs.le h1 hi) (pow_nonneg hs.le _)
        (mul_nonneg shiftCost_pos.le he)
    _ = |x 56| / s^56 * s^3 * shiftCost * e := by ring
    _ = _ := by rw [hh,loss]

theorem restore_estimate {x : BoundarySpace} (h : x 56 ≠ 0) {s : ℝ}
    (hs : 0 < s) (h1 : s ≤ 1) (ha : |offset x s| ≤ 1)
    {z : Full} (hz : z ∈ rawHorizontal ∪ rawTilted) :
    infDist x (completed full56) ≤ 8 * loss x s * dist (project (straight x s)) z := by
  obtain ⟨q,hq,dq,rfl,prog⟩ := lift_raw hz
  let p := unscale x s (offset x s) q
  have hp : p.coeff 56 ≠ 0 := (top_unscale hs dq.le hq).trans_ne h
  have good : splice x p ∈ completed full56 :=
    subset_closure (s:=lift full56)
      (restore_low x p (unscale_cap _ _ _ _ dq.le) hp (unscale_program _ _ _ _ prog))
  refine (infDist_le_dist_of_mem good).trans ?_
  rw [mul_assoc]
  have he : 0 ≤ loss x s * dist (project (straight x s)) (project q) :=
    mul_nonneg (loss_pos h hs).le dist_nonneg
  apply dist_of_bounds (by decide) _ _ he
  intro i
  by_cases lo : i.val < 3
  · rw [splice_low _ _ lo,sub_self,abs_zero]
    exact he
  · rw [splice_high _ _ (by omega)]
    exact observed_cost h hs h1 ha dq.le hq i (by omega)

theorem reduced_to_full {x : BoundarySpace} (h : x 56 ≠ 0) {s : ℝ}
    (hs : 0 < s) (h1 : s ≤ 1) (ha : |offset x s| ≤ 1) :
    infDist x (completed full56) ≤
      8 * loss x s * infDist (project (straight x s)) jointBoundary56 := by
  have hp : 0 < 8 * loss x s := mul_pos (by norm_num) (loss_pos h hs)
  have ne : (rawHorizontal ∪ rawTilted).Nonempty :=
    ⟨_,Or.inr (tilted_anchor 0)⟩
  rw [jointBoundary56,infDist_closure,←div_le_iff₀' hp,le_infDist ne]
  exact fun _ hz => (div_le_iff₀' hp).mpr (restore_estimate h hs h1 ha hz)

#print axioms undo_exact
#print axioms observed_cost
#print axioms restore_estimate
#print axioms reduced_to_full
end
end Ch6Upper.Plane56.Axis
