module
public import Ch6Upper.Plane56RowLipschitz
public import Ch6Upper.Plane56LargeReadout

@[expose] public section

/-! Embed the compact family of section targets in the full sphere
comparison. Its worst projection cost does not involve either error. -/
namespace Ch6Upper.Plane56.Dominant
open Polynomial StructureCompetition.IsolatedGaps MultiplicationBudget.DropUnion
open MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets Metric
open Ch6Upper.Plane56.Axis Ch6Upper.Plane56.MeasureRows Ch6Upper.Plane56.QuarticLine
noncomputable section
set_option maxHeartbeats 3900000
set_option maxRecDepth 26000

def sectionVec (x : Base) (a : ℝ) : BoundarySpace :=
  WithLp.toLp 2 fun i => (sectionPoly x a).coeff i.val

theorem vec_project (x : Base) (a : ℝ) :
    project (make (avoidDecode (sectionVec x a))) = pair x a := by
  have h : make (avoidDecode (sectionVec x a)) = sectionPoly x a :=
    make_inv (Nat.lt_succ_of_le (centered x a).1)
  rw [h,projection]

theorem section_family {M : ℝ} (hm : 1 ≤ M) {x : Base} (hx : x ∈ unitBox56)
    {a : ℝ} (ha : |a| ≤ M) : Family (sectionVec x a) M := by
  refine ⟨?_,(centered x a).2.1,(centered x a).2.2⟩
  have hb (i : Fin 51) : |x i| ≤ 1 := abs_le.mpr ((mem_unitBox56 x).mp hx i)
  intro i
  change |(sectionPoly x a).coeff i.val| ≤ M
  by_cases h : i.val < 55
  · have e : (sectionPoly x a).coeff i.val = sectionRows x a ⟨i.val,h⟩ :=
      low_rows (sectionRows x a) ⟨i.val,h⟩
    rw [e]
    simp only [sectionRows]
    split_ifs
    · exact (hb _).trans hm
    · exact ha
    · exact (hb _).trans hm
    · rw [abs_zero]; exact zero_le_one.trans hm
  rcases (by omega : i.val = 55 ∨ i.val = 56) with eq|eq
  · rw [eq,(centered x a).2.2,abs_zero]; exact zero_le_one.trans hm
  · rw [eq,(centered x a).2.1,abs_one]; exact hm

theorem anchor_zero : zeroHigh = 0 := by
  apply PiLp.ext
  intro i
  change (if i.val=50 then ((X:ℝ[X])^56).coeff 3 else
    ((X:ℝ[X])^56).coeff (i.val+5)) = 0
  rw [coeff_X_pow,coeff_X_pow]
  split_ifs <;> first | rfl | omega

theorem unit_projection_bound {x : Base} (hx : x ∈ unitBox56) (a : ℝ) :
    infDist (pair x a) jointBoundary56 ≤ 8 := by
  have hy : pair zeroHigh a ∈ jointBoundary56 :=
    subset_closure (s:=rawHorizontal ∪ rawTilted) (Or.inr (tilted_anchor a))
  refine (infDist_le_dist_of_mem hy).trans ?_
  rw [dist_same_height,anchor_zero,dist_zero_right]
  have hb (i : Fin 51) : |x i| ≤ 1 := abs_le.mpr ((mem_unitBox56 x).mp hx i)
  simpa only [mul_one] using norm_of_bounds (by decide : 51 ≤ 64) x zero_le_one hb

#print axioms vec_project
#print axioms section_family
#print axioms unit_projection_bound
end
end Ch6Upper.Plane56.Dominant
