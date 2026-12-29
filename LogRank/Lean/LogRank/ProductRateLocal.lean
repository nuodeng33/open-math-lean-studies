module

public import LogRank.ProductRateProtocol

/-! Allow a fresh choice of a large rectangle and of both Gram matrices at each restriction. This yields a uniform communication estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ProductRate

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real JointPick PairLaw PairEstimate
variable {a b c e p θ δ t μ : ℝ}

set_option exponentiation.threshold 2000

open PairBand PairCut PairBlock
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
  {f : X → Y → Bool} {w : Bool}
  {z u E : Matrix Y Z ℝ} {v l D : Matrix X I ℝ}

def Each (f : X → Y → Bool) (k q : ℕ) : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (l : A ↪ X) (v : B ↪ Y), Patch (fun i y => f (l i) (v y)) k q

theorem local_cost (hk : 64 ≤ k) (hr : (commMatrix f).rank ≤ r) (hh : height r ≤ k)
    (h : Each f k q) :
    detCommComplexity f ≤ 20*k^1411+(height r+1)*q := by
  have hu : detCommComplexity f ≤ Cascade.price r (q+(8*k^1410+3)) 0 := by
    by_contra! hd
    obtain ⟨A,B,_,_,_,_,l,v,ht⟩ := persist hk hr hh hd
    exact ht (h l v)
  apply hu.trans
  have hv := price_le hk hh
  unfold price Cascade.price at hv
  unfold Cascade.price
  linarith only [hv]

theorem estimated (hk : 64 ≤ k) (hr : (commMatrix f).rank ≤ r) (hh : height r ≤ k)
    (h : Each f k k) : Computes f (22*k^1411) := by
  apply (computes_iff _).mpr
  apply (local_cost hk hr hh h).trans
  have he : k^2 ≤ k^1411 := Nat.pow_le_pow_right (by omega) (by decide)
  have ht : height r+1 ≤ 2*k := by omega
  linarith only [he,Nat.mul_le_mul_right k ht]

omit [Fintype X] [Fintype Y] in
theorem of_constant {b : Bool} (hk : 1 ≤ k) (h : ∀ x y, f x y = b) :
    Cheap f k := by
  refine ⟨Unit,Unit,inferInstance,inferInstance,Matrix.of fun _ _ => 1,
    Matrix.of fun _ _ => 1,fun i => ?_,fun y => ?_,?_,?_,?_⟩
  · simp [dotProduct]
  · simp [dotProduct]
  · exact (rank_le_card_width _).trans (by simpa using Nat.one_le_pow k 2 (by decide))
  · exact (rank_le_card_width _).trans (by simpa using Nat.one_le_pow k 2 (by decide))
  refine ⟨Unit,inferInstance,fun _ => Matrix.of fun _ _ => 1,
    fun _ => Matrix.of fun _ _ => if b then -1 else 1,?_,?_,?_⟩
  · intro i j
    simpa [dotProduct] using (show (1:ℝ) ≤ k by exact_mod_cast hk)
  · intro i j
    cases b <;> simpa [dotProduct] using (show (1:ℝ) ≤ k by exact_mod_cast hk)
  intro i y j x
  simp [dotProduct,Paths.signed,h]

theorem of_short (h : Computes f m) (hm : m < k) : Patch f k k := by
  obtain ⟨S,_,T,_,hs,ht,_,b,hh⟩ :=
    large_block_of_two_covers (by positivity : 0 < 2^m+2^m)
      (h.covers false) (h.covers true) univ univ
  rw [card_univ,← Nat.mul_two,← pow_succ] at hs ht
  refine ⟨S,T,?_,?_,of_constant (b := b) (by omega) (fun x y => hh _ x.property _ y.property)⟩
  · exact hs.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hm))
  exact ht.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hm))

end LogRank.ProductRate
