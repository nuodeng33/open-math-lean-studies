module

public import LogRank.ErasureCube

/-! The budget for restricting the points and the budget for restricting the labels need not be the same. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {S A' : Finset X} {T B' : Finset Y}

theorem Core.force (hc : Core f s c S T) (hs : A' ⊆ S) (ht : B' ⊆ T)
    (hx : S.card ≤ 2^a*A'.card) (hy : T.card ≤ 2^q*B'.card)
    (h₁ : a+1 ≤ c) (h₂ : q+(4*b+height s*d) ≤ c)
    (E : Matrix ↥A' ↥B' ℝ) (he : s*nnz E ≤ b*(A'.card*B'.card)) :
    ∃ n > d, Nonempty (Cube (block f A' B') E n) := by
  have hn : ¬ Small (block f A' B') E d :=
    fun hw => hc.few_impossible hs ht hx hy h₁ h₂ he (hw.few s)
  unfold Small at hn
  push Not at hn
  obtain ⟨m,u,h⟩ := hn
  exact ⟨m,h,⟨u⟩⟩

theorem Core.directions (hc : Core f s c S T) (hs : A' ⊆ S) (ht : B' ⊆ T)
    (hx : S.card ≤ 2^q*A'.card) (hy : T.card ≤ 2^q*B'.card)
    (h : q+(4*b+height s*d)+1 ≤ c)
    (E : Matrix ↥A' ↥B' ℝ) (F : Matrix ↥B' ↥A' ℝ)
    (he : s*nnz E ≤ b*(A'.card*B'.card)) (hf : s*nnz F ≤ b*(B'.card*A'.card)) :
    (∃ n > d, Nonempty (Cube (block f A' B') E n)) ∧
    (∃ m > d, Nonempty (Cube (block (Function.swap f) B' A') F m)) :=
  ⟨hc.force hs ht hx hy (by omega) (by omega) E he,
    hc.swap.force ht hs hy hx (by omega) (by omega) F hf⟩

end LogRank.Erasure
