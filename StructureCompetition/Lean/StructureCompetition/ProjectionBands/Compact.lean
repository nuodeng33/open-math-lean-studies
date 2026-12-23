module

public import StructureCompetition.SemiGeometry.Parameters

/-! A unique point minimizing a continuous objective on moving compact intervals
depends continuously on the parameter, including where the interval collapses. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Polynomial RealProjection SemiGeometry Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [TopologicalSpace E]

abbrev Segment := ↥(Icc (0:ℝ) 1)

def along (a b : ℝ) (t : Segment) := a + (b-a)*t.val

lemma along_range {a b : ℝ} (h : a ≤ b) (t : Segment) : along a b t ∈ Icc a b := by
  have hn := sub_nonneg.mpr h
  exact ⟨le_add_of_nonneg_right (mul_nonneg hn t.property.1),
    by unfold along; linarith only [mul_le_mul_of_nonneg_left t.property.2 hn]⟩

lemma along_fill {a b y : ℝ} (h : y ∈ Icc a b) : ∃ t, along a b t = y := by
  rcases (h.1.trans h.2).eq_or_lt with e|e
  · exact ⟨⟨0,le_rfl,zero_le_one⟩,by simp [along,le_antisymm h.1 (h.2.trans_eq e.symm)]⟩
  have hp := sub_pos.mpr e
  refine ⟨⟨(y-a)/(b-a),div_nonneg (sub_nonneg.mpr h.1) hp.le,
    (div_le_one hp).mpr (sub_le_sub_right h.2 a)⟩,?_⟩
  change a+(b-a)*((y-a)/(b-a)) = y
  rw [mul_div_cancel₀ _ hp.ne',add_sub_cancel]

theorem moving_min {a b f : E → ℝ} {V : E × ℝ → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hv : Continuous V) (hab : ∀ x, a x ≤ b x)
    (pick : ∀ x y, f x = y ↔ y ∈ Icc (a x) (b x) ∧
      ∀ z ∈ Icc (a x) (b x), V (x,y) ≤ V (x,z)) :
    Continuous f := by
  let r : E × Segment → ℝ := fun z => along (a z.1) (b z.1) z.2
  have hr : Continuous r := by unfold r along; fun_prop
  let g : E × Segment → ℝ := fun z => V (z.1,r z)
  have hg : Continuous g := hv.comp (continuous_fst.prodMk hr)
  let S : Set (E × Segment) := ⋂ t : Segment, {z | g z ≤ g (z.1,t)}
  have hs : IsClosed S := isClosed_iInter fun _ =>
    isClosed_le hg (hg.comp (continuous_fst.prodMk continuous_const))
  rw [continuous_iff_isClosed]
  intro K hK
  have eq : f ⁻¹' K = Prod.fst '' (S ∩ r ⁻¹' K) := by
    ext x
    constructor
    · intro hx
      obtain ⟨inside,minimal⟩ := (pick x _).mp rfl
      obtain ⟨t,ht⟩ := along_fill inside
      refine ⟨(x,t),⟨mem_iInter.mpr fun u => ?_,?_⟩,rfl⟩
      · change V (x,along (a x) (b x) t) ≤ V (x,along (a x) (b x) u)
        rw [ht]
        exact minimal _ (along_range (hab x) u)
      · change along (a x) (b x) t ∈ K
        rwa [ht]
    · rintro ⟨⟨x,t⟩,⟨hs',hk⟩,rfl⟩
      have he : f x = r (x,t) := by
        refine (pick x _).mpr ⟨along_range (hab x) t,?_⟩
        intro y hy
        obtain ⟨u,rfl⟩ := along_fill hy
        exact mem_iInter.mp hs' u
      exact show f x ∈ K from he.symm ▸ (show r (x,t) ∈ K from hk)
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (hs.inter (hK.preimage hr))

end
end StructureCompetition.ProjectionBands
