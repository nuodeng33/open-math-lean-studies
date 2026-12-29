module

public import LogRank.AbundantRefine

/-! Deterministically thin the classes while keeping many labels clean on every queried coordinate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem Balanced.run (h : Balanced f N t) (hN : 0 < N) {V₀ : Finset Y}
    (hi : Intact E t V₀) (n : ℕ) :
    ∃ (U : Finset X) (V : Finset Y), U.card ≤ n ∧ V ⊆ V₀ ∧
      (32*t-1)^n*V₀.card ≤ (32*t)^n*V.card ∧
      (∀ i ∈ U, ∀ y ∈ V, E i y = 0) ∧ Narrow f U N t n := by
  induction n with
  | zero =>
    refine ⟨∅,V₀,by simp,Subset.rfl,by simp,by simp,fun y => .inr ?_⟩
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact card_le_univ _
  | succ n ih =>
    obtain ⟨U,V,hu,hv,hr,he,ht⟩ := ih
    have hv' : Intact E t V := fun y hy => hi y (hv hy)
    obtain ⟨A,ha,hw⟩ := half hv'
    obtain ⟨x,hx,hs⟩ := h.split hN (tag f U) A ha
    refine ⟨insert x U,keep E V x,(card_insert_le ..).trans (Nat.succ_le_succ hu),
      (filter_subset _ _).trans hv,?_,?_,Narrow.step ht hs⟩
    · rw [pow_succ',pow_succ,mul_assoc,mul_assoc]
      apply (Nat.mul_le_mul_left _ hr).trans
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ (hw x hx)
    intro i h₁ y h₂
    rcases mem_insert.mp h₁ with rfl|h₃
    · exact (mem_filter.mp h₂).2
    exact he i h₃ y (mem_filter.mp h₂).1

end LogRank.Abundant
