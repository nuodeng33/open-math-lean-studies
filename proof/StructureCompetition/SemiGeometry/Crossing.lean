module

public import StructureCompetition.SemiGeometry.Trapping

/-! A neighborhood of every simple zero contains a uniform pair of sign tests. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology Polynomial
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {p : Param E} {x : E} {t : ℝ}

lemma cross_limits (hp : value (point x) t p = 0) (hn : value (point x) t (derivative p) ≠ 0)
    {V : Set ℝ} (hv : V ∈ 𝓝 t) :
    ∃ l r, t ∈ Ioo l r ∧ Ioo l r ⊆ V ∧ ∀ᶠ y in 𝓝 x,
      SameSign (value (point x) t (derivative p)) (-value (point y) l p) ∧
      SameSign (value (point x) t (derivative p)) (value (point y) r p) := by
  have h := sign_near (value_continuous (point x) (derivative p)) hn
  obtain ⟨l,r,ht,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hv h)
  obtain ⟨u,hu,he⟩ := slope_match (p := p.map (point x)) ht.1
  obtain ⟨v,hv',he'⟩ := slope_match (p := p.map (point x)) ht.2
  rw [derivative_map] at he he'
  have hL : SameSign (value (point x) t (derivative p))
      (value (point x) t p - value (point x) l p) :=
    (hi (show u ∈ Ioo l r from ⟨hu.1,hu.2.trans ht.2⟩)).2.trans he.symm
  have hR : SameSign (value (point x) t (derivative p))
      (value (point x) r p - value (point x) t p) :=
    (hi (show v ∈ Ioo l r from ⟨ht.1.trans hv'.1,hv'.2⟩)).2.trans he'.symm
  rw [hp,zero_sub] at hL
  rw [hp,sub_zero] at hR
  refine ⟨l,r,ht,fun _ h => (hi h).1,?_⟩
  filter_upwards [sign_near (value_fixed p l).neg (hL.ne.mp hn),
    sign_near (value_fixed p r) (hR.ne.mp hn)] with y hy hy'
  exact ⟨hL.trans hy,hR.trans hy'⟩

end

end StructureCompetition.SemiGeometry
