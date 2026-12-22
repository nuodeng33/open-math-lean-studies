module

public import StructureCompetition.MomentComparison.DualCone
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Combination

/-! Compactness of the actual convex hull by conic reduction in one extra dimension. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric Module
open scoped RealInnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem finite_mixture {S : Set V} {x : V} (h : x ∈ convexHull ℝ S) :
    ∃ (n : ℕ) (v : Fin n → V) (w : Fin n → ℝ),
      n ≤ finrank ℝ (V × ℝ) ∧ (∀ i, v i ∈ S) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  let f : S → V × ℝ := fun y => (y.val,1)
  have hc : (x,1) ∈ Conic f := by
    obtain ⟨ι,_,w,v,hw,he,hv,rfl⟩ := mem_convexHull_iff_exists_fintype.mp h
    have e : ((∑ i, w i • v i), (1 : ℝ)) = ∑ i, w i • f ⟨v i,hv i⟩ := by
      apply Prod.ext
      · rw [Prod.fst_sum]
        rfl
      · rw [Prod.snd_sum]
        change 1 = ∑ i, w i * 1
        simpa using he.symm
    rw [e]
    exact Conic.sum _ fun i _ => Conic.scale (Conic.generator _ _) (hw i)
  obtain ⟨n,v,w,hn,hw,he⟩ := Conic.bounded hc
  refine ⟨n,fun i => (v i).val,w,hn,fun i => (v i).property,hw,?_,?_⟩
  · have hs := congrArg Prod.snd he
    rw [Prod.snd_sum] at hs
    change (∑ i, w i * 1) = 1 at hs
    simpa using hs
  · have hs := congrArg Prod.fst he
    rw [Prod.fst_sum] at hs
    exact hs

def mixSet (S : Set V) (n : ℕ) : Set V :=
  (fun z : (Fin n → V) × (Fin n → ℝ) => ∑ i, z.2 i • z.1 i) ''
    ({v | ∀ i, v i ∈ S} ×ˢ ({w | ∀ i, w i ∈ Set.Icc 0 1} ∩ {w | ∑ i, w i = 1}))

omit [FiniteDimensional ℝ V] in
lemma compact_mixSet {S : Set V} (h : IsCompact S) (n : ℕ) : IsCompact (mixSet S n) := by
  have h₁ : IsCompact {v : Fin n → V | ∀ i, v i ∈ S} :=
    isCompact_pi_infinite fun _ => h
  have h₂ : IsCompact {w : Fin n → ℝ | ∀ i, w i ∈ Set.Icc 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have h₃ : IsClosed {w : Fin n → ℝ | ∑ i, w i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  exact (h₁.prod (h₂.inter_right h₃)).image (by fun_prop)

theorem compact_hull {S : Set V} (h : IsCompact S) : IsCompact (convexHull ℝ S) := by
  have e : convexHull ℝ S = ⋃ n : Fin (finrank ℝ (V × ℝ)+1), mixSet S n.val := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n,v,w,hn,hv,hw,he,hs⟩ := finite_mixture hx
      refine ⟨⟨n,Nat.lt_succ_of_le hn⟩,(v,w),⟨hv,⟨fun i => ⟨hw i,?_⟩,he⟩⟩,hs⟩
      exact (Finset.single_le_sum (f := w) (fun j _ => hw j) (Finset.mem_univ i)).trans_eq he
    · rintro ⟨n,⟨v,w⟩,⟨hv,hw,he⟩,rfl⟩
      exact mem_convexHull_of_exists_fintype w v (fun i => (hw i).1) he hv rfl
  rw [e]
  exact isCompact_iUnion fun n => compact_mixSet h _

end

end StructureCompetition.MomentComparison
