module

public import StructureCompetition.Intrinsic.PositiveImage

/-! Lowering the height leaves only the constraints active at the given base point. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace HeightRule
variable {P ι : Type*} [TopologicalSpace P] (c : HeightRule P ι) (k : ℕ)

lemma below {s : I} (hs : 0 < (s:ℝ)) {V : Set I} (hv : V ∈ 𝓝 s) :
    ∃ t ∈ V, 0 < (t:ℝ) ∧ (t:ℝ) < s := by
  obtain ⟨u,hu,sub⟩ := (mem_nhds_subtype _ _ _).mp hv
  have h : u ∩ Ioi (0:ℝ) ∈ 𝓝[<] (s:ℝ) :=
    nhdsWithin_le_nhds (inter_mem hu (lt_mem_nhds hs))
  obtain ⟨a,⟨ha,h₁⟩,h₂⟩ := Filter.nonempty_of_mem (inter_mem h self_mem_nhdsWithin)
  exact ⟨⟨a,le_of_lt h₁,(le_of_lt h₂).trans s.property.2⟩,sub ha,h₁,h₂⟩

theorem slack [Finite ι] (z : c.space k) (t : I) (lt : (t:ℝ) < c.height k z) :
    ∀ᶠ x in 𝓝 (c.project k z), ∀ i, c.r i (c.project k z) ≠ 0 →
      (t:ℝ)*c.h i x ^ k ≤ c.r i x := by
  apply eventually_all.mpr
  intro i
  by_cases hi : c.r i (c.project k z) = 0
  · exact Eventually.of_forall fun _ h => (h hi).elim
  have hp : (t:ℝ)*c.h i (c.project k z) ^ k < c.r i (c.project k z) := by
    rcases (pow_nonneg (c.nh i (c.project k z)) k).eq_or_lt with h|h
    · rw [← h,mul_zero]
      exact lt_of_le_of_ne (c.nr _ _) (Ne.symm hi)
    exact (mul_lt_mul_of_pos_right lt h).trans_le (z.property i)
  have ho : IsOpen {x | (t:ℝ)*c.h i x ^ k < c.r i x} :=
    isOpen_lt (continuous_const.mul ((c.ch i).pow k)) (c.cr i)
  exact Filter.mem_of_superset (ho.mem_nhds hp) fun _ h _ => le_of_lt h

def testSet (x : P) := {u ∈ c.domain | ∀ i, c.r i x = 0 → c.h i u ^ k ≤ c.r i u}

theorem neighborhood_lower [Finite ι] {z : c.space k} (hz : z ∈ c.positive k)
    {U : Set (c.space k)} (hu : U ∈ 𝓝 z) :
    ∃ W ∈ 𝓝 (c.project k z), W ∩ c.testSet k (c.project k z) ⊆
      c.project k '' (U ∩ c.positive k) := by
  obtain ⟨V,hv,sub⟩ := (mem_nhds_subtype _ _ _).mp hu
  obtain ⟨A,B,op,hx,oq,hs,inside⟩ := mem_nhds_prod_iff'.mp hv
  obtain ⟨t,ht,hp,lt⟩ := below hz (oq.mem_nhds hs)
  refine ⟨_,inter_mem (op.mem_nhds hx) (c.slack k z t lt),?_⟩
  rintro x ⟨⟨ha,ok⟩,_,test⟩
  have hm : (x,t) ∈ c.space k := by
    intro i
    by_cases hi : c.r i (c.project k z) = 0
    · exact (mul_le_of_le_one_left (pow_nonneg (c.nh _ _) k) t.property.2).trans (test i hi)
    exact ok i hi
  exact ⟨⟨(x,t),hm⟩,⟨sub (inside ⟨ha,ht⟩),hp⟩,rfl⟩

end HeightRule

end
end StructureCompetition.Intrinsic
