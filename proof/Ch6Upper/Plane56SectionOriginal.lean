module
public import Ch6Upper.Plane56SectionModel
public import Ch6Upper.Plane56FullDensity
public import Ch6Upper.Plane56AxisDecode
public import Ch6Upper.Plane56DominantError
public import Ch6Upper.Plane56BoxCoordinates
public import Ch6Upper.Plane56Cone
public import Hist56.PhysicalFlags

@[expose] public section

/-! An open miss for the original degree-56 coefficient model, including the
nonzero leading coefficient, is equivalent to a genuine interval overlap.
No normalization bound on the high block and no axis seed are needed. -/
namespace Ch6Upper.Plane56.Intervals
open Set Metric Polynomial StructureCompetition.IsolatedGaps
open MultiplicationBudget.DropUnion MF25.ChapterSix.HistoryJets MF25.ChapterSix.Quartic
open MF25.ChapterSix.UpperComplete MF25.ChapterSix.RealHistory
open Ch6Upper.Plane56.Axis Ch6Upper.Plane56.ThinError Ch6Upper.Plane56.Dominant
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000

theorem dense_implies_covered (dense : Dense full56) :
    jointBoundary56 = univ := by
  have listed := MF25.ChapterSix.OriginalEndpoint.complete_density.mp dense
  apply eq_univ_of_forall
  intro z
  obtain ⟨h,p,rfl⟩ := atPlane_cover z
  let x := baseAt h p.2
  let a := p.1
  let u := sectionVec x a
  let M := ∑ i : Fin 57, |u i|
  have family : Family u M := by
    refine ⟨?_,(QuarticLine.centered x a).2.1,(QuarticLine.centered x a).2.2⟩
    exact fun i => Finset.single_le_sum (f:=fun j : Fin 57 => |u j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hp : 0 < projectionCost M := by
    have r := rowCost_pos family.nonneg
    have s := shiftCost_pos
    unfold projectionCost
    positivity
  have hu : u ∈ closure (lift (wordUnion56 listed32)) :=
    (in_completed (S:=wordUnion56 listed32) u).mpr (listed (avoidDecode u))
  change pair x a ∈ closure (rawHorizontal ∪ rawTilted)
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨y,hy,dist⟩ := Metric.mem_closure_iff.mp hu (min (1/2) (ε/projectionCost M))
    (lt_min (by norm_num) (div_pos he hp))
  obtain ⟨hd,hδ⟩ := lt_min_iff.mp dist
  have nz : y 56 ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (family.near_pos hd.le)).ne'
  refine ⟨project (straight y 1),into_reduced nz hy,?_⟩
  have b := family.project_near hd.le
  unfold u at b
  rw [vec_project] at b
  exact b.trans_lt ((lt_div_iff₀' hp).mp hδ)

private theorem admissible_scale (x : BoundarySpace) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ |offset x s| ≤ 1 := by
  let c := |x 55 / x 56|
  have hc : 0 ≤ c := abs_nonneg _
  let s := 1/(1+c)
  have hp : 0 < s := by unfold s; positivity
  have small : c*s ≤ 1 := by
    unfold s
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    linarith
  refine ⟨s,hp,(div_le_one (by positivity : 0 < 1+c)).mpr (by linarith),?_⟩
  change |-(x 55 / x 56 * s^1)/56| ≤ 1
  rw [abs_div,abs_neg,pow_one,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 56),
    div_le_one (by norm_num)]
  exact small.trans (by norm_num)

theorem covered_implies_degree56 (full : jointBoundary56 = univ)
    {v : VectorAt 56} (hv : v 56 ≠ 0) : v ∈ closure full56 := by
  let x := avoidEncode v
  obtain ⟨s,hs,h1,ha⟩ := admissible_scale x
  have zero := reduced_to_full (x:=x) hv hs h1 ha
  have hit : project (straight x s) ∈ jointBoundary56 := full.symm ▸ mem_univ _
  rw [infDist_zero_of_mem hit,mul_zero] at zero
  have anchor : (completed full56).Nonempty :=
    ⟨0,origin (listed_nonempty.mono listed32_subset_full) full_stable⟩
  have good : x ∈ closure (lift full56) :=
    (isClosed_closure.mem_iff_infDist_zero anchor).mpr (le_antisymm zero infDist_nonneg)
  exact (in_completed (S:=full56) x).mp good

theorem dense_leading : Dense {v : VectorAt 56 | v 56 ≠ 0} := by
  intro v
  by_cases hv : v 56 ≠ 0
  · exact subset_closure hv
  push Not at hv
  let f := fun t : ℝ => v + t • (fun _ : Fin 57 => (1:ℝ))
  have cont : Continuous f := by unfold f;fun_prop
  have incl : MapsTo f (Ioi 0) {u : VectorAt 56 | u 56 ≠ 0} := by
    intro t ht
    change v 56 + t*1 ≠ 0
    rw [hv,zero_add,mul_one]
    exact (show 0 < t from ht).ne'
  have key := incl.closure cont (show (0:ℝ) ∈ closure (Ioi 0) by rw [closure_Ioi];exact self_mem_Ici)
  simpa only [f,zero_smul,add_zero] using key

theorem original_density_iff : Dense full56 ↔ jointBoundary56 = univ := by
  refine ⟨dense_implies_covered,?_⟩
  intro h
  have sub : {v : VectorAt 56 | v 56 ≠ 0} ⊆ closure full56 := fun _ hv =>
    covered_implies_degree56 h hv
  exact fun x => closure_minimal sub isClosed_closure (dense_leading x)

def openMiss56 := ∃ U : Set (VectorAt 56), IsOpen U ∧ U.Nonempty ∧
  ∀ v ∈ U, v 56 ≠ 0 ∧ v ∉ closure full56

theorem open_miss_iff : openMiss56 ↔ ¬ Dense full56 := by
  constructor
  · rintro ⟨U,_,⟨v,hv⟩,miss⟩ dense
    exact (miss v hv).2 (dense v)
  intro fail
  let U := {v : VectorAt 56 | v 56 ≠ 0} ∩ (closure full56)ᶜ
  have op : IsOpen U :=
    (isOpen_ne_fun (continuous_apply 56) continuous_const).inter isClosed_closure.isOpen_compl
  refine ⟨U,op,?_,fun _ hv => hv⟩
  by_contra empty
  have sub : {v : VectorAt 56 | v 56 ≠ 0} ⊆ closure full56 := by
    intro v hv
    by_contra outside
    exact empty ⟨v,hv,outside⟩
  exact fail fun x => closure_minimal sub isClosed_closure (dense_leading x)

theorem original_gap_iff_overlap :
    openMiss56 ↔ ∃ (h : Upper) (p : Pt) (b : ℝ), (overlap h p b).Nonempty := by
  rw [open_miss_iff,original_density_iff,← actual_joint_miss_iff]

theorem original_rational_gap_iff :
    openMiss56 ↔ ∃ (v : Fin 50 → ℚ) (b t : ℚ),
      (0:ℝ) < (t:ℝ) ∧ graphFailure (ratHigh v) b t :=
  original_gap_iff_overlap.trans rational_graph_iff

theorem original_rational_miss_iff :
    openMiss56 ↔ ∃ (v : Fin 50 → ℚ) (w : ℚ × ℚ),
      ratPlane w ∉ jointSlice (ratHigh v) := by
  rw [open_miss_iff,original_density_iff,← rational_plane]

#print axioms original_rational_gap_iff
#print axioms original_rational_miss_iff
#print axioms dense_implies_covered
#print axioms covered_implies_degree56
#print axioms original_density_iff
#print axioms open_miss_iff
#print axioms original_gap_iff_overlap
end
end Ch6Upper.Plane56.Intervals

/-! Identification with the exact-degree target space of the chapter. -/
namespace Ch6Upper.Plane56.Intervals
open Set Ch6Upper.Plane56.ThinError MF25.ChapterSix.UpperComplete
open MF25.ChapterSix.HistoryJets MF25.ChapterSix.Quartic
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 22000

theorem target_gap (x : TypicalCost.Targets 56) :
    x ∈ TypicalCost.H 8 56 ↔ x.val ∉ closure full56 := by
  change x ∉ closure (TypicalCost.E 8 56) ↔ x.val ∉ closure (attainable 8 56)
  rw [closure_subtype,TypicalCost.image_E_eq_exactOutputs,← exact_at_budget]

theorem target_gap_iff_open : (TypicalCost.H 8 56).Nonempty ↔ openMiss56 := by
  constructor
  · rintro ⟨x,hx⟩
    exact open_miss_iff.mpr fun dense => (target_gap x).mp hx (dense x.val)
  · rintro ⟨U,_,⟨v,hv⟩,outside⟩
    obtain ⟨nz,miss⟩ := outside v hv
    exact ⟨⟨v,nz⟩,(target_gap ⟨v,nz⟩).mpr miss⟩

theorem degree56_gap_iff_overlap :
    (TypicalCost.H 8 56).Nonempty ↔
    ∃ (h : Upper) (p : Pt) (b : ℝ), (overlap h p b).Nonempty :=
  target_gap_iff_open.trans original_gap_iff_overlap

theorem positive_error_iff_overlap : 0 < allError ↔
    ∃ (h : Upper) (p : Pt) (b : ℝ), (overlap h p b).Nonempty :=
  eight_gap.trans degree56_gap_iff_overlap

theorem degree56_typical_iff : 8 < TypicalCost.tau 56 (by decide) ↔
    ∃ (h : Upper) (p : Pt) (b : ℝ), (overlap h p b).Nonempty := by
  rw [← not_le,TypicalCost.tau_le_iff_actual_dense,← TypicalCost.dense_iff_ambient,
    ← degree56_gap_iff_overlap]
  constructor
  · intro fail
    by_contra empty
    exact fail fun x => by
      by_contra miss
      exact empty ⟨x,miss⟩
  · rintro ⟨x,hx⟩ dense
    exact hx (dense x)

theorem degree56_gap_iff_rational_graph :
    (TypicalCost.H 8 56).Nonempty ↔
    ∃ (v : Fin 50 → ℚ) (b t : ℚ), (0:ℝ) < (t:ℝ) ∧ graphFailure (ratHigh v) b t :=
  degree56_gap_iff_overlap.trans rational_graph_iff

#print axioms target_gap
#print axioms degree56_gap_iff_overlap
#print axioms positive_error_iff_overlap
#print axioms degree56_typical_iff
#print axioms degree56_gap_iff_rational_graph
end
end Ch6Upper.Plane56.Intervals
