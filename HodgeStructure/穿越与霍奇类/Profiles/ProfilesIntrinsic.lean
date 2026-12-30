import ProfilesLower

open Set StructureCompetition
open scoped Classical Topology
noncomputable section
namespace Profiles

variable {U I : Type} [TopologicalSpace U] [Fintype I]
variable {S : U → Set I} {u : U} {z : I → ℝ}

variable [Nonempty I] [Nonempty U] {j : ℕ}

variable [TotallyDisconnectedSpace U]

theorem intrinsic (S : U → Set I) :
    (∀ (Q : Type) [TopologicalSpace Q] (q : Q → Data S),
      Continuous q → Function.Surjective q →
        ∀ [Nonempty (ConnectedComponents (robustLocus (out S ∘ q)))],
        ∀ j ≥ 1, cost S j ≤ W_R (out S ∘ q) (tests I) j) ∧
    (∀ (Q : Type) [TopologicalSpace Q] (q : Q → Data S),
      Continuous q → Function.Surjective q →
        ∀ [Nonempty (ConnectedComponents (stableCore (out S ∘ q)))],
        ∀ j ≥ 1, cost S j ≤ W_M (out S ∘ q) (tests I) j) ∧
    (Continuous (universalProj (out S)) ∧
      Function.Surjective (universalProj (out S)) ∧
      (∀ j ≥ 1, W_R (out S ∘ universalProj (out S)) (tests I) j = cost S j) ∧
      (∀ j ≥ 1, W_M (out S ∘ universalProj (out S)) (tests I) j = cost S j)) := by
  obtain ⟨r,m,h,q,_,_,e⟩ := theorem1_simultaneous_minimum (out S)
  obtain ⟨a,b,_⟩ := e (compact I) (nonempty I)
  refine ⟨?_,?_,h,q,fun j hj => (a j hj).trans (binary S hj),
    fun j hj => (b j hj).trans (binary S hj)⟩
  · intro Q _ s t v _ j hj
    rw [←binary S hj]
    exact r Q s t v (compact I) (nonempty I) j hj
  · intro Q _ s t v _ j hj
    rw [←binary S hj]
    exact m Q s t v (compact I) (nonempty I) j hj

end Profiles
