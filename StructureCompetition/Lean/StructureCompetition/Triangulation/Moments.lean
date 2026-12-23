module

public import StructureCompetition.Triangulation.Prism

/-! Mass and first moment for finite barycentric weights. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

namespace Prism

variable {V T : Type} [Fintype V] [Fintype T] {n : ℕ}

variable {z z' : V × T → ℝ} {x : V → ℝ} {a b : V → ℝ}

omit [Fintype T] in
lemma weighted_le (hz : ∀ i, 0 ≤ x i) (h : ∀ i, 0 < x i → a i ≤ b i) :
    weight a x ≤ weight b x := by
  apply Finset.sum_le_sum
  intro i _
  rcases (hz i).eq_or_lt with e|lt
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (h i lt) lt.le

omit [Fintype T] in
lemma weighted_strict (hz : ∀ i, 0 ≤ x i) (h : ∀ i, 0 < x i → a i ≤ b i)
    {i : V} (hi : 0 < x i) (hs : a i < b i) :
    weight a x < weight b x := by
  refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left hs hi⟩
  intro j _
  rcases (hz j).eq_or_lt with e|lt
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (h j lt) lt.le

lemma base_support (hz : normalized z) (v : V) :
    v ∈ support (base z) ↔ ∃ t, 0 < z (v,t) := by
  change 0 < ∑ t, z (v,t) ↔ _
  constructor
  · intro h
    by_contra! he
    exact h.not_ge (Finset.sum_nonpos fun t _ => he t)
  rintro ⟨t,h⟩
  exact h.trans_le (Finset.single_le_sum (f := fun t => z (v,t))
    (fun _ _ => hz.1 _) (Finset.mem_univ t))

lemma base_mono (hz : normalized z) (hw : normalized z')
    (sub : support z ⊆ support z') : support (base z) ⊆ support (base z') := by
  intro v hv
  obtain ⟨t,ht⟩ := (base_support hz v).mp hv
  exact (base_support hw v).mpr ⟨t,sub (a := (v,t)) ht⟩

lemma base_eq_support (hz : normalized z) (hw : normalized z')
    (e : support z = support z') : support (base z) = support (base z') :=
  Subset.antisymm (base_mono hz hw e.subset) (base_mono hw hz e.symm.subset)

lemma over_base (z : V × T → ℝ) (b : V → ℝ) :
    weight (fun p => b p.1) z = weight b (base z) :=
  (weighted_base z b).symm

end Prism

end
end StructureCompetition.Triangulation
