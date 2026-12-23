module

public import StructureCompetition.IsolatedGaps.Tails

/-! Original fold-constrained extensions. Integrated from the independent literal-cone verification. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set MeasureTheory
open scoped Polynomial
noncomputable section

def literalAdded (c : ℝ) : (l : Level) → Set (VectorAt l.degree)
  | .six => ∅
  | .seven => ∅
  | .eight => saturate 56 (fun p => ∃ V, Basic .six c V ∧ Output V 2 p)

def literal (l : Level) (c : ℝ) := baseSet l c ∪ literalAdded c l

theorem compare (l : Level) (c : ℝ) :
    baseSet l c ⊆ literal l c ∧ literal l c ⊆ total l c := by
  refine ⟨subset_union_left,union_subset_union (Subset.refl _) ?_⟩
  cases l
  · exact Subset.refl _
  · exact Subset.refl _
  rintro _ ⟨p,⟨V,hv,ho⟩,hd,ht,a,b,ha,rfl⟩
  exact ⟨p,⟨V,hv.prepared,ho⟩,hd,ht,a,b,ha,rfl⟩

theorem dense_rule (l : Level) (c : ℝ) (A : Set (VectorAt l.degree))
    (lo : baseSet l c ⊆ A) (hi : A ⊆ total l c) :
    Dense A ↔ 1/2≤ |(l.budget:ℝ)-c| := by
  refine ⟨fun ha => (total_dense ..).mp (ha.mono hi),fun hc => ?_⟩
  exact Measure.dense_of_ae ((leading_ae l.degree).mono (fun y hy => lo (exact_all hc hy)))

theorem actual_gap (j l : Level) : ¬Dense (literal l j.budget) ↔ l=j := by
  obtain ⟨ha,hb⟩ := compare l j.budget
  rw [dense_rule _ _ _ ha hb,not_le]
  exact (joint_gap l j.budget).symm.trans (isolate j l)

theorem open_off_closure (l : Level) (c : ℝ) (hc : |(l.budget:ℝ)-c|<1/2) :
    ∃ x : VectorAt l.degree, ∃ ε : ℝ, 0<ε ∧
      ∀ y∈Metric.ball x ε, y∉closure (literal l c) := by
  obtain ⟨x,ε,hε,h⟩ := (total_gap l c).mpr hc
  exact ⟨x,ε,hε,fun y hy hm => h hy (closure_mono (compare l c).2 hm)⟩

theorem off_exact (j l : Level) (hne : l≠j) (x : VectorAt l.degree)
    (hx : (make x).coeff l.degree≠0) : x∈literal l j.budget := by
  have hd : Dense (literal l j.budget) := Classical.byContradiction (fun hh => hne ((actual_gap j l).mp hh))
  obtain ⟨ha,hb⟩ := compare l j.budget
  exact ha (exact_all ((dense_rule _ _ _ ha hb).mp hd) hx)

open MomentComparison

theorem literal_scale {a : ℝ} (ha : a≠0) {l : Level} {c : ℝ} {x : VectorAt l.degree}
    (hx : x∈literal l c) : a • x∈literal l c := by
  rcases hx with hh|hh
  · exact Or.inl (saturated_scale (P := InImage l c) (fun _ h => h.scale a) ha hh)
  right
  cases l
  · exact (notMem_empty _ hh).elim
  · exact (notMem_empty _ hh).elim
  refine saturated_scale (P := fun p => ∃ V, Basic .six c V ∧ Output V 2 p) ?_ ha hh
  rintro p ⟨V,hv,S,hs,hp⟩
  exact ⟨V,hv,S,hs,mul_C_mem _ hp⟩

theorem zero_literal (l : Level) (c : ℝ) : 0∈closure (literal l c) := by
  apply closure_mono (compare l c).1
  exact drop_closure (make_get (0 : VectorAt l.degree) ⟨l.degree,by omega⟩) c

noncomputable def literalCone (l : Level) (c : ℝ) : Cone (EuclideanAt l.degree) where
  carrier := (readCoeffs l.degree) ⁻¹' closure (literal l c)
  closed := isClosed_closure.preimage (readCoeffs l.degree).continuous
  smul a x hx := by
    rw [mem_preimage,map_smul]
    by_cases hz : a=0
    · rw [hz,zero_smul];exact zero_literal l c
    exact map_mem_closure (show Continuous (fun y : VectorAt l.degree => a • y) by fun_prop)
      hx (fun _ hy => literal_scale hz hy)
  spans := by
    let e := readCoeffs l.degree
    obtain ⟨x,hx⟩ := region_nonempty l
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨e.symm x,interior_maximal ?_ ((negative_open l).preimage e.continuous) ?_⟩
    · exact fun y hy => Submodule.subset_span (show e y ∈ closure (literal l c) from
        closure_mono (compare l c).1 (region_closure l c hy))
    rw [mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
    exact hx

theorem literal_zero (l : Level) (c : ℝ) :
    (literalCone l c).error=0 ↔ 1/2≤ |(l.budget:ℝ)-c| := by
  have hz : 0∈(literalCone l c).carrier := by
    change readCoeffs l.degree 0∈closure (literal l c)
    rw [map_zero]
    exact zero_literal l c
  obtain ⟨ha,hb⟩ := compare l c
  rw [cone_zero_iff _ hz,← dense_rule _ _ _ ha hb]
  constructor
  · intro h x
    obtain ⟨y,rfl⟩ := (readCoeffs l.degree).surjective x
    exact h y
  exact fun h x => h (readCoeffs l.degree x)

theorem literal_positive (j l : Level) :
    0<(literalCone l j.budget).error ↔ l=j := by
  have h := (literalCone l j.budget).error_nonneg
  rw [lt_iff_le_and_ne,and_iff_right h,ne_eq,eq_comm,literal_zero,not_le]
  exact (joint_gap l j.budget).symm.trans (isolate j l)

end

end StructureCompetition.IsolatedGaps
