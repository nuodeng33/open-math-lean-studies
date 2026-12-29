module

public import LogRank.SlotMixSharp
public import LogRank.ProductRateCriterion
public import LogRank.GraphExponent

/-! Exponential separation of a global representation from the local test on every restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMix

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t M : ℝ}

open ProductRate

theorem every {f : X → Y → Bool} (h : Computes f k) : Each f 1 (k+1) := by
  intro A B _ _ _ _ l v
  have hh := h.pullInputs l v
  obtain ⟨S,_,T,_,hs,ht,_,b,he⟩ :=
    large_block_of_two_covers (by positivity : 0 < 2^k+2^k)
      (hh.covers false) (hh.covers true) univ univ
  rw [card_univ,← Nat.mul_two,← pow_succ] at hs ht
  exact ⟨S,T,hs,ht,ProductRate.of_constant (b := b) le_rfl
    (fun x y => he _ x.property _ y.property)⟩

/-- No fixed polynomial in the bit length of actual rank can replace
a freshly chosen large rectangle by a single choice on the entire table. -/
theorem separate (A p N : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (f : X → X → Bool),
      N ≤ (commMatrix f).rank ∧
      detCommComplexity f ≤ 6*height (commMatrix f).rank ∧
      Each f 1 (6*height (commMatrix f).rank+1) ∧
      ∀ k ≤ A * (height (commMatrix f).rank)^p, ¬ Cheap f k := by
  obtain ⟨m,_,hm⟩ := FourTree.beats_polynomial (x := 1) (y := 2) (by decide)
    (by decide) (A*20^p) p
  let n := m+16+N
  have hn : 16 ≤ n := by unfold n; omega
  have hp := protocol hn
  refine ⟨Domain n,inferInstance,exampleTable n,?_,hp,every ((computes_iff _).mpr hp),?_⟩
  · exact le_trans (by unfold n; omega : N ≤ n) ((large n).le.trans (letters_rank hn))
  intro k hk
  apply hard hn
  have hs := (height_mono (rank_limit n)).trans (height_limit hn)
  apply (hk.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs p))).trans
  have h := hm n (by unfold n; omega)
  rw [one_pow,mul_one] at h
  rw [mul_pow,← mul_assoc]
  exact h.trans (Nat.pow_le_pow_right (by decide) (show n ≤ 4*n by omega))

end LogRank.SlotMix
