module

public import LogRank.PeriodReturn

/-! Two short public selections, followed by one derivative protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open LogRankConjecture
variable {G : Type} [AddCommGroup G] [Fintype G] {B : Finset G}
  {f : X → G → Bool} {c d L r : ℕ}

theorem select_cost (r d : ℕ) : 2^d * (r+1) ≤ 2^(d+height r) := by
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (lt_two_height r))

theorem few {s r : ℕ} (h : s ≤ 2^r) : s < 2^(r+1) := by
  rw [pow_succ]
  have := Nat.two_pow_pos r
  omega

theorem constant_rows [Fintype X] (hf : Fast f c) (hr : (bitMatrix f).rank ≤ r)
    (hB : Fintype.card G ≤ 2^d * B.card)
    (b : Bool) (h : ∀ x, ∀ y ∈ B, f x y = b) : Computes f (d+height r+c) := by
  let q := representative (Function.swap f)
  have hc := few ((column_card f).trans (Nat.pow_le_pow_right (by decide) hr))
  let g (y : Set.range (Function.swap f)) (x : X) := f x (q y)
  have hg := (shift_extract q hB).compute (Nat.two_pow_pos _) hc (select_cost r d) g
    (fun T ht => translate_strip hf q ht b h)
  have he : (fun x y => g (Set.rangeFactorization (Function.swap f) y) x) = f := by
    funext x y
    exact congrFun (representative_apply (Function.swap f) (Set.rangeFactorization
      (Function.swap f) y)) x
  rw [← he]
  exact hg.swap.pullInputs id (Set.rangeFactorization (Function.swap f))

omit [Fintype G] in
theorem Fast.rows (hf : Fast f c) (a : Y → X) :
    Fast (fun y z => f (a y) z) c :=
  fun x => (hf x).pullInputs a id

theorem from_block (hf : Fast f c) [Fintype X] (hr : (bitMatrix f).rank ≤ r)
    (he : ∀ A : Finset X, A.Nonempty → Block f A univ d) :
    Extracts (fun A => Computes (strip f A) (d+height r+c)) (2^d) := by
  intro A
  by_cases ha : A.Nonempty
  · obtain ⟨S,hs,B,_,ht,hb,b,h⟩ := he A ha
    rw [card_univ] at hb
    exact ⟨S,hs,ht,constant_rows (hf.rows (Subtype.val : ↥S → X))
      ((rank_pullInputs f _ id).trans hr) hb b (fun x => h x x.property)⟩
  exact ⟨A,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),.leaf false,
    funext fun x => (ha ⟨x,x.property⟩).elim,Nat.zero_le _⟩

end LogRank.Periods
