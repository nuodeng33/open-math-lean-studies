module
public import Ch6Upper.Plane56BoxCoordinates
public import Ch6Upper.Plane56DominantError
public import Ch6Upper.Plane56Comparison
public import Ch6Upper.Plane56ExteriorWord
public import Ch6Upper.Plane56JointValue

@[expose] public section

/-! The compact quartic interval allows use of a single Lipschitz
bound. For distant raw approximants the fixed monomial anchor suffices. -/
namespace Ch6Upper.Plane56.Dominant
open Metric Set MultiplicationBudget.DropUnion
open MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open MF25.ChapterSix.RealHistory MF25.ChapterSix.UpperComplete
open Ch6Upper.Plane56.Axis Ch6Upper.Plane56.MeasureRows
open Ch6Upper.Plane56.QuarticLine Ch6Upper.Plane56.ThinError
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000

def uniformCost (M : ℝ) := max (projectionCost M) 16

lemma uniform_pos (M : ℝ) : 0 < uniformCost M :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 16) (le_max_right _ _)

theorem raw_compare {M : ℝ} (hm : 1 ≤ M) {x : Base} (hx : x ∈ unitBox56)
    {a : ℝ} (ha : |a| ≤ M) {y : BoundarySpace} (hy : y ∈ lift (wordUnion56 listed32)) :
    infDist (pair x a) jointBoundary56 ≤ uniformCost M * dist (sectionVec x a) y := by
  have h := section_family hm hx ha
  by_cases hd : dist (sectionVec x a) y ≤ 1/2
  · have hn : y 56 ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (h.near_pos hd)).ne'
    have hz : project (straight y 1) ∈ jointBoundary56 :=
      subset_closure (s:=rawHorizontal ∪ rawTilted) (into_reduced hn hy)
    have hb := h.project_near hd
    rw [vec_project] at hb
    exact (infDist_le_dist_of_mem hz).trans
      (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
  · have hb : 8 ≤ 16 * dist (sectionVec x a) y := by linarith only [hd]
    exact (unit_projection_bound hx a).trans
      (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))

theorem listed_compare {M : ℝ} (hm : 1 ≤ M) {x : Base} (hx : x ∈ unitBox56)
    {a : ℝ} (ha : |a| ≤ M) :
    infDist (pair x a) jointBoundary56 ≤ uniformCost M *
      infDist (sectionVec x a) (completed (wordUnion56 listed32)) := by
  have ne : (lift (wordUnion56 listed32)).Nonempty := by
    obtain ⟨z,hz⟩ := listed_nonempty
    exact ⟨avoidEncode z,hz⟩
  rw [completed,infDist_closure,←div_le_iff₀' (uniform_pos M),le_infDist ne]
  exact fun _ hy => (div_le_iff₀' (uniform_pos M)).mpr (raw_compare hm hx ha hy)

theorem upper_estimate :
    ∃ C : ℝ, 0 < C ∧ jointValue ≤ C * allError := by
  obtain ⟨k,hk,h⟩ := listed_pointwise
  let M : ℝ := max 1 (cutoff 1)
  have hm : 1 ≤ M := le_max_left _ _
  have hm0 : 0 < M := zero_lt_one.trans_le hm
  have hu := uniform_pos M
  refine ⟨uniformCost M * (8 * M) * k,by positivity,?_⟩
  obtain ⟨x,hx,a,ha,g⟩ := unit_box_maximizer
  have e : jointValue = infDist (pair x a) jointBoundary56 := g.csSup_eq
  have ha' : |a| ≤ M := (abs_le.mpr ha).trans (le_max_right _ _)
  have b := norm_of_bounds (by decide : 57 ≤ 64) (sectionVec x a) hm0.le (section_family hm hx ha').bounded
  rw [e]
  refine (listed_compare hm hx ha').trans ?_
  calc
    _ ≤ uniformCost M * (‖sectionVec x a‖ * (k * allError)) :=
      mul_le_mul_of_nonneg_left (h _) hu.le
    _ ≤ uniformCost M * ((8*M) * (k * allError)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right b (mul_nonneg hk.le eight_range.1)) hu.le
    _ = _ := by ring

#print axioms raw_compare
#print axioms listed_compare
#print axioms upper_estimate
end
end Ch6Upper.Plane56.Dominant
