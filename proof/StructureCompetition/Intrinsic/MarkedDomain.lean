module

public import StructureCompetition.Intrinsic.TopVertex
public import StructureCompetition.Intrinsic.VertexRule

/-! On the closed complex the ambient height constraints reduce to the marked vertex tests. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Marked
open RealProjection SemiGeometry Metric
open scoped Classical
variable {V : Type} [Fintype V] [PartialOrder V]
  {x y : V → ℝ} {K : Set (V → ℝ)} {D : Set V}

lemma rule_test (g : Guard K) (D : Set V) :
    x ∈ (rule g D).domain ↔ x ∈ K ∧ ∀ j ∉ D, above j x = 0 → trim (x j) = 0 := by
  constructor
  · intro hx
    exact ⟨(g.zero x).mp (hx none rfl),fun i hi => hx (some ⟨i,hi⟩)⟩
  rintro ⟨hx,h⟩ (_|i)
  · exact fun _ => (g.zero x).mpr hx
  exact h i.val i.property

lemma rule_domain (g : Guard K) (D : Set V) (hn : ∀ x ∈ K, normalized x)
    (hc : ∀ x ∈ K, ∀ i ∈ support x, ∀ j ∈ support x, i ≤ j ∨ j ≤ i) :
    (rule g D).domain = stratum K D := by
  ext x
  rw [rule_test]
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨i,hi⟩ := top_vertex (hn x hx) (hc x hx)
    exact ⟨hx,i,(condition (hn x hx) hi).mp h,hi⟩
  rintro ⟨hx,i,hd,hi⟩
  exact ⟨hx,(condition (hn x hx) hi).mpr hd⟩

lemma vertical_iff (g : Guard K) (hx : x ∈ K) (h : normalized x)
    {s : ℝ} {k : ℕ} (hk : 0 < k) :
    s ∈ (rule g D).vertical k x ↔ s ∈ Icc (0:ℝ) 1 ∧
      ∀ i ∉ D, s*x i^k ≤ ∑ j ∈ higher i, x j := by
  constructor
  · rintro ⟨hs,he⟩
    refine ⟨hs,fun i hi => ?_⟩
    have le : s*trim (x i)^k ≤ above i x := he (some ⟨i,hi⟩)
    simpa only [above,h.trim_eq] using le
  rintro ⟨hs,he⟩
  refine ⟨hs,?_⟩
  rintro (_|i)
  · change s*g.val x ^ k ≤ 0
    rw [(g.zero x).mpr hx,zero_pow hk.ne',mul_zero]
  change s*trim (x i.val)^k ≤ above i.val x
  simpa only [above,h.trim_eq] using he i.val i.property

end Marked

end
end StructureCompetition.Intrinsic
