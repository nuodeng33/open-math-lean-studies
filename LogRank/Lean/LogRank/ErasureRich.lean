module

public import LogRank.ErasureCore

/-! On the same two input sets, charge for restricting one side, for arbitrary erasures, and for the number of observed patterns. -/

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

theorem Core.few_impossible (hc : Core f s c S T) (hs : A' ⊆ S) (ht : B' ⊆ T)
    (hx : S.card ≤ 2^a*A'.card) (hy : T.card ≤ 2^q*B'.card)
    (h₁ : a+1 ≤ c) (h₂ : q+(4*b+z) ≤ c)
    {E : Matrix ↥A' ↥B' ℝ} (he : s*nnz E ≤ b*(A'.card*B'.card)) :
    ¬ Few (block f A' B') E s z := by
  have hi := hc.high
  have hu := hc.left.inherit hs hx h₁
  have hv := hc.right.inherit ht hy h₂
  intro hp
  exact hv ((clean_side hu.nonempty hv.nonempty (by omega) hc.rank (by omega) he hp).resolve_left hu)

theorem Core.traces (hc : Core f s c S T) (hs : A' ⊆ S) (ht : B' ⊆ T)
    (hx : S.card ≤ 2^a*A'.card) (hy : T.card ≤ 2^q*B'.card)
    (h₁ : a+1 ≤ c) (h₂ : q+(4*b+z) ≤ c)
    (E : Matrix ↥A' ↥B' ℝ) (he : s*nnz E ≤ b*(A'.card*B'.card)) :
    ∃ m ≤ s, ∃ l : Fin m ↪ ↥A', 2^z < (patterns (block f A' B') E l).card := by
  have hh := hc.few_impossible hs ht hx hy h₁ h₂ he
  unfold Few at hh
  push Not at hh
  exact hh

theorem Core.both (hc : Core f s c S T) (hs : A' ⊆ S) (ht : B' ⊆ T)
    (hx : S.card ≤ 2^q*A'.card) (hy : T.card ≤ 2^q*B'.card)
    (h : q+(4*b+z)+1 ≤ c)
    (E : Matrix ↥A' ↥B' ℝ) (F : Matrix ↥B' ↥A' ℝ)
    (he : s*nnz E ≤ b*(A'.card*B'.card)) (hf : s*nnz F ≤ b*(B'.card*A'.card)) :
    ¬ Few (block f A' B') E s z ∧ ¬ Few (block (Function.swap f) B' A') F s z :=
  ⟨hc.few_impossible hs ht hx hy (by omega) (by omega) he,
    hc.swap.few_impossible ht hs hy hx (by omega) (by omega) hf⟩

end LogRank.Erasure
