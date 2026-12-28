module

public import Specialization.Constraint

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Variations.Route ReverseBounds AlgebraicBoundary

/-- A finite description of the specialization argument. Each prefix
can be extended, with at most the original loss budget of exclusions.
All sets here consist of actual integers, including degree zero. -/
structure Branches (n r : ℕ) (c : ℕ → ℕ) (initial : ℕ → Finset ℕ)
    (states : ℕ → Finset ℕ → Prop) : Prop where
  original : ∀ i ≤ n, states i (initial i)
  card : ∀ i ≤ n, ∀ D, states i D → D.card = i+2
  extend : ∀ i j, i ≤ j → j ≤ n → ∀ D, states i D → ∃ E, D ⊆ E ∧ states j E
  choose : ∀ i < n, ∀ D, states i D →
    ∃ F ⊆ D, F.Nonempty ∧ ∀ x ∈ F,
      ∃ G ⊆ D, G.Nonempty ∧ (D.card-F.card) + (D.card-G.card) ≤ c i ∧
        ∀ y ∈ G, ∃ E, D ⊆ E ∧ states (i+1) E ∧ x+y ∈ E
  cut : ∀ k l, k+l=n → ∀ D, states k D → ∀ i ≤ k,
    Constraint D k l r (∑ j ∈ Finset.range i, c j)

variable {K : Type} [Field K] [CharZero K] {P : Route K} {p : K[X]}
  {b m n r : ℕ}

theorem branches (valid : P.Valid b n) (hit : p ∈ P.V n) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    Branches n r (P.loss ⊤) P.old (Reached P) :=
  ⟨fun _ le => original valid le,fun _ le _ h => h.card valid le,
    fun _ _ le end' _ h => h.extend valid le end',fun _ lt _ h => h.choose valid lt,
    fun _ _ cut _ h _ le => h.earlier valid hit hd hi cut le⟩

theorem necessary (h : NoIdentity m r) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (P : Route K) (n : ℕ) (p : K[X]),
      n ≤ m ∧ P.Valid (2^m) n ∧ p ∈ P.V n ∧ p.natDegree = r ∧
      AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val) ∧
      r + P.charges n ≤ totalCost n ∧
      Branches n r (P.loss ⊤) P.old (Reached P) ∧
      ∀ I ⊆ Finset.range n, ∀ d M : ℕ, 0 < d → d ≤ M → (∀ j ∈ I, P.z j ≤ M) →
        (max ((I.card:ℝ)-d) 0)^2 / (level M-level d+2) ≤
          ∑ j ∈ I, ((P.loss ⊤ j:ℝ)+1) := by
  obtain ⟨K,_,_,P,n,p,le,valid,hit,hd,hi,bound,energy⟩ := Variations.estimate h
  exact ⟨K,inferInstance,inferInstance,P,n,p,le,valid,hit,hd,hi,bound,
    branches valid hit hd hi,energy⟩

end
end MultiplicationBudget.Specialization
