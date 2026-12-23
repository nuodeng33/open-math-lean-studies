module

public import StructureCompetition.IsolatedGaps.SlopeSemi

/-! Adding genuine programs and moving slopes simultaneously preserves the exact joint error test. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set RealProjection MomentComparison
open scoped Polynomial
noncomputable section

def augmented (l : Level) (c : ℝ) := enhanced l c (thick l)

variable {l : Level} {c : ℝ}

lemma augmented_semi (l : Level) (c : ℝ) : Semi (fun x => x ∈ augmented l c) :=
  ((semi_total l c).or (semi_genuine l)).or (semi_thick l)

lemma total_subset (l : Level) (c : ℝ) : total l c ⊆ augmented l c :=
  subset_union_left.trans subset_union_left

lemma augmented_scale {x : VectorAt l.degree} (h : x ∈ augmented l c) {a : ℝ} (ha : a ≠ 0) :
    a • x ∈ augmented l c := by
  rcases h with (h|h)|h
  · exact .inl (.inl (total_scale h ha))
  · exact .inl (.inr (genuine_scale h ha))
  exact .inr (thick_scale h ha)

theorem augmented_dense (l : Level) (c : ℝ) :
    Dense (augmented l c) ↔ 1/2 ≤ |displacement l c| := enhanced_dense (thick_misses l)

def augmentedModel (l : Level) (c : ℝ) : Cone (EuclideanAt l.degree) where
  carrier := (readCoeffs l.degree) ⁻¹' closure (augmented l c)
  closed := isClosed_closure.preimage (readCoeffs l.degree).continuous
  smul a x hx := by
    rw [mem_preimage,map_smul]
    by_cases ha : a = 0
    · rw [ha,zero_smul]
      exact closure_mono (total_subset l c) (lower_zero l c)
    exact map_mem_closure (show Continuous (fun y : VectorAt l.degree => a • y) by fun_prop)
      hx (fun _ h => augmented_scale h ha)
  spans := by
    apply top_unique
    rw [← (closedModel l c).spans]
    exact Submodule.span_mono (Set.preimage_mono (closure_mono (total_subset l c)))

theorem augmented_closed_semi (l : Level) (c : ℝ) :
    Semi (fun x => x ∈ (augmentedModel l c).carrier) :=
  (SemiGeometry.semi_closure (augmented_semi l c)).preimage
    (PMap.linear (readCoeffs l.degree).toLinearEquiv.toLinearMap)

def strongError (l : Level) (c : ℝ) := (augmentedModel l c).error

theorem strong_zero (l : Level) (c : ℝ) :
    strongError l c = 0 ↔ 1/2 ≤ |displacement l c| := by
  have hz : 0 ∈ (augmentedModel l c).carrier := by
    change readCoeffs l.degree 0 ∈ closure (augmented l c)
    rw [map_zero]
    exact closure_mono (total_subset l c) (lower_zero l c)
  rw [strongError,cone_zero_iff _ hz,← augmented_dense]
  constructor
  · intro h x
    obtain ⟨y,rfl⟩ := (readCoeffs l.degree).surjective x
    exact h y
  exact fun h x => h (readCoeffs l.degree x)

theorem strong_isolated (j l : Level) : 0 < strongError l j.budget ↔ l = j := by
  have h : 0 ≤ strongError l j.budget := (augmentedModel l j.budget).error_nonneg
  rw [lt_iff_le_and_ne,and_iff_right h,ne_eq,eq_comm,strong_zero,not_le,← joint_gap,isolate]

theorem strong_no_transfer {j l : Level} (h : l ≠ j) (C α : ℝ) (hα : 0 < α) :
    C * strongError l j.budget ^ α < strongError j j.budget := by
  have hn : strongError l j.budget = 0 := by
    rw [strong_zero,← joint_zero]
    exact off_error h
  rw [hn,Real.zero_rpow hα.ne',mul_zero,strong_isolated]

end

end StructureCompetition.IsolatedGaps
