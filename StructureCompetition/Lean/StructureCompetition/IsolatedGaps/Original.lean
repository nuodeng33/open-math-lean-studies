module

public import StructureCompetition.IsolatedGaps.LiteralProperties

/-! Positive and zero errors for the original model, also with the two explicit strengthenings combined. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set RealProjection MeasureTheory MomentComparison
open scoped Polynomial
noncomputable section

def joint (l : Level) (c : ℝ) := literal l c ∪ genuine l ∪ thick l

variable {l : Level} {c : ℝ} {x : VectorAt l.degree}

lemma literal_subset : literal l c ⊆ joint l c := subset_union_left.trans subset_union_left

lemma joint_upper : joint l c ⊆ augmented l c :=
  union_subset_union (union_subset_union (compare l c).2 (Subset.refl _)) (Subset.refl _)

lemma joint_semi (l : Level) (c : ℝ) : Semi (fun x => x ∈ joint l c) :=
  ((literal_semi l c).or (semi_genuine l)).or (semi_thick l)

lemma joint_scale (hx : x ∈ joint l c) {a : ℝ} (ha : a ≠ 0) : a • x ∈ joint l c := by
  rcases hx with (h|h)|h
  · exact .inl (.inl (literal_scale ha h))
  · exact .inl (.inr (genuine_scale h ha))
  exact .inr (thick_scale h ha)

theorem joint_line (h : x ∈ joint l c) : HasLine (joint l c) x := by
  rcases h with (h|h)|h
  · exact (literal_line h).mono literal_subset
  · exact (genuine_line h).mono (subset_union_right.trans subset_union_left)
  cases l
  · exact (Set.notMem_empty _ h).elim
  · exact (Set.notMem_empty _ h).elim
  exact (slope_line h).mono subset_union_right

theorem joint_convex (l : Level) (c : ℝ) (x : VectorAt l.degree) (u : Plane) :
    Convex ℝ (connectedComponentIn
      {v : Plane | x + perturb l.degree v ∉ closure (joint l c)} u) :=
  (plane_ruled (S := joint l c) (fun _ h => joint_line h) x).convex_component u

theorem original_dense (l : Level) (c : ℝ) :
    Dense (joint l c) ↔ 1/2 ≤ |displacement l c| := by
  constructor
  · exact fun h => (augmented_dense l c).mp (h.mono joint_upper)
  have he := compare l c
  exact fun h => ((dense_rule l c _ he.1 he.2).mpr h).mono literal_subset

def jointCone (l : Level) (c : ℝ) : Cone (EuclideanAt l.degree) where
  carrier := (readCoeffs l.degree) ⁻¹' closure (joint l c)
  closed := isClosed_closure.preimage (readCoeffs l.degree).continuous
  smul a x hx := by
    rw [mem_preimage,map_smul]
    by_cases ha : a = 0
    · rw [ha,zero_smul]
      exact closure_mono literal_subset (zero_literal l c)
    exact map_mem_closure (show Continuous (fun y : VectorAt l.degree => a • y) by fun_prop)
      hx (fun _ h => joint_scale h ha)
  spans := by
    apply top_unique
    rw [← (literalCone l c).spans]
    exact Submodule.span_mono (Set.preimage_mono (closure_mono literal_subset))

theorem jointCone_zero (l : Level) (c : ℝ) :
    (jointCone l c).error = 0 ↔ 1/2 ≤ |displacement l c| := by
  have hz : 0 ∈ (jointCone l c).carrier := by
    change readCoeffs l.degree 0 ∈ closure (joint l c)
    rw [map_zero]
    exact closure_mono literal_subset (zero_literal l c)
  rw [cone_zero_iff _ hz,← original_dense]
  constructor
  · intro h x
    obtain ⟨y,rfl⟩ := (readCoeffs l.degree).surjective x
    exact h y
  exact fun h x => h (readCoeffs l.degree x)

theorem original_no_transfer {j l : Level} (h : l ≠ j) (C α : ℝ) (hα : 0 < α) :
    C * (literalCone l j.budget).error ^ α < (literalCone j j.budget).error ∧
    C * (jointCone l j.budget).error ^ α < (jointCone j j.budget).error := by
  have hl := (joint_zero l j.budget).mp (off_error h)
  have h₁ := (literal_zero l j.budget).mpr hl
  have h₂ := (jointCone_zero l j.budget).mpr hl
  have he := (jointCone j j.budget).error_nonneg
  rw [h₁,h₂,Real.zero_rpow hα.ne',mul_zero]
  refine ⟨(literal_positive j j).mpr rfl,he.lt_of_ne (Ne.symm ?_)⟩
  rw [ne_eq,jointCone_zero,not_le,← positive_window]
  exact (isolated_error j j).mpr rfl

end

end StructureCompetition.IsolatedGaps
