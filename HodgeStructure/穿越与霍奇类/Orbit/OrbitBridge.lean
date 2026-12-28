import OrbitCharacter

open StructureCompetition SupportChoice Set Filter Topology Module
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace OrbitBudget
variable {I G J : Type} [Fintype I] [Fintype G] [Fintype J]

open scoped Classical
variable [AddCommGroup G] [Nontrivial G] [TopologicalSpace G] [DiscreteTopology G]
  [Nonempty I] (a : I → AddChar G ℂ)

/-- Keep the selected translate in the source even if the required output is zero. -/
abbrev Response (a : I → AddChar G ℂ) := spec (orbit a) (Tests G)

theorem intrinsic {j : ℕ} (hj : 1 ≤ j) :
    W_R (out (Response a)) (sphereK I (Tests G)) j = cost (orbit a) (Tests G) j ∧
    W_M (out (Response a)) (sphereK I (Tests G)) j = cost (orbit a) (Tests G) j ∧
    ∀ (D : Type) [TopologicalSpace D] (q : D → Pts (Response a)),
      Continuous q → Function.Surjective q →
      (Nonempty (ConnectedComponents (robustLocus (out (Response a) ∘ q))) →
        cost (orbit a) (Tests G) j ≤ W_R (out (Response a) ∘ q) (sphereK I (Tests G)) j) ∧
      (Nonempty (ConnectedComponents (stableCore (out (Response a) ∘ q))) →
        cost (orbit a) (Tests G) j ≤ W_M (out (Response a) ∘ q) (sphereK I (Tests G)) j) := by
  have hu : Upper (Response a) := by
    intro g
    simp [nhds_discrete]
  have := tests_ne (G := G)
  obtain ⟨x,hx,-⟩ := uniform (J := Tests G) _ (char_unit a)
  exact minimum (Response a) hu (Set.finite_range _) compactK ⟨x,hx⟩ hj

/-- The original two scores attain the common full accuracy exactly when all
group elements are available. Any continuous surjection still obeys the lower bound. -/
theorem matched_iff (ha : Function.Injective a) (hc : Covers a)
    {j : ℕ} (hj : 1 ≤ j) :
    (W_R (out (Response a)) (sphereK I (Tests G)) j = gap I ↔ Fintype.card G ≤ j) ∧
    (W_M (out (Response a)) (sphereK I (Tests G)) j = gap I ↔ Fintype.card G ≤ j) := by
  obtain ⟨hr,hs,-⟩ := intrinsic a hj
  rw [hr, hs]
  have h : cost (orbit a) (Tests G) j = gap I ↔ Fintype.card G ≤ j := by
    refine ⟨fun he => ?_, char_full a ha⟩
    by_contra! hj'
    obtain ⟨h₁,h₂⟩ := char_short a hc hj hj'
    exact (lt_irrefl _) (lt_of_lt_of_le h₁ (h₂.trans_eq he))
  exact ⟨h,h⟩

theorem every_presentation (hc : Covers a) {j : ℕ} (hj : 1 ≤ j)
    (hm : j < Fintype.card G) (D : Type) [TopologicalSpace D]
    (q : D → Pts (Response a)) (hq : Continuous q) (hs : Function.Surjective q) :
    gap I < missGap I (Tests G) ∧
    (Nonempty (ConnectedComponents (robustLocus (out (Response a) ∘ q))) →
      missGap I (Tests G) ≤ W_R (out (Response a) ∘ q) (sphereK I (Tests G)) j) ∧
    (Nonempty (ConnectedComponents (stableCore (out (Response a) ∘ q))) →
      missGap I (Tests G) ≤ W_M (out (Response a) ∘ q) (sphereK I (Tests G)) j) := by
  obtain ⟨l,r⟩ := (intrinsic a hj).2.2 D q hq hs
  obtain ⟨g,e⟩ := char_short a hc hj hm
  exact ⟨g,fun h => e.trans (l h),fun h => e.trans (r h)⟩

end OrbitBudget
