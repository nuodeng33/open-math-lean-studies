import ProfilesList

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type} [TopologicalSpace U] [Fintype I]
variable {S : U → Set I} {u : U} {z : I → ℝ}

variable [Nonempty I] [Nonempty U] {j : ℕ}

variable [TotallyDisconnectedSpace U]

theorem barrier (hj : 1 ≤ j)
    (h : ∀ f : Fin j → U, ∃ i : I, ∀ x, i ∉ S (f x))
    (k : ∀ i, ∃ u, i ∈ S u) :
    (∀ (Q : Type) [TopologicalSpace Q] (q : Q → Data S),
      Continuous q → Function.Surjective q →
      ∀ [Nonempty (ConnectedComponents (robustLocus (out S ∘ q)))],
      1 ≤ W_R (out S ∘ q) (tests I) j) ∧
    W_R (out S ∘ universalProj (out S)) (tests I) j = 1 ∧
    W_R (out S ∘ universalProj (out S)) (tests I) (Fintype.card I) = 0 ∧
    W_M (out S) (tests I) j = 1 ∧
    W_M (out S) (tests I) (Fintype.card I) = 0 := by
  have d := simultaneous h
  have t := flexible k
  have a : 1 ≤ Fintype.card I := Fintype.card_pos
  have b : cost S j = 1 := ite_eq_right d
  have r : cost S (Fintype.card I) = 0 := ite_eq_left t
  obtain ⟨q,_,_,_,v,_⟩ := intrinsic S
  refine ⟨?_,(v j hj).trans b,(v _ a).trans r,denied d hj,hit t a⟩
  intro Q _ g gc gs _
  exact b ▸ q Q g gc gs j hj

end Profiles
