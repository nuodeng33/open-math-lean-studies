module

public import LogRank.Growth
public import LogRank.Messages
public import LogRank.PredictionTransfer
public import LogRank.WalshMinor

/-! Two addresses select a pair of letters from the opposite lists. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.SlotTable
open Finset Matrix LogRankConjecture

abbrev Input (m : ℕ) (D : Type) := Fin m × (Fin m → D)

def table (m : ℕ) {D : Type} (H : D → D → Bool) :
    Input m D → Input m D → Bool := fun x y => H (x.2 y.1) (y.2 x.1)

theorem rank_le (m : ℕ) {D : Type} [Fintype D] (H : D → D → Bool) :
    (commMatrix (table m H)).rank ≤ m * m * Fintype.card D := by
  classical
  let A : Matrix (Input m D) (Fin m × Fin m × D) ℝ :=
    Matrix.of fun x t => if t.1 = x.1 ∧ t.2.2 = x.2 t.2.1 then 1 else 0
  let B : Matrix (Fin m × Fin m × D) (Input m D) ℝ :=
    Matrix.of fun t y => if t.2.1 = y.1 then commMatrix H t.2.2 (y.2 t.1) else 0
  have he : commMatrix (table m H) = A * B := by
    ext x y
    rw [Matrix.mul_apply,sum_eq_single_of_mem (x.1,y.1,x.2 y.1) (mem_univ _)]
    · simp [A,B]
      rfl
    rintro ⟨p,q,a⟩ _ h
    by_cases hq : q = y.1
    · subst q
      have hn : ¬ (p = x.1 ∧ a = x.2 y.1) := by
        rintro ⟨rfl,rfl⟩
        exact h rfl
      simp [A,hn]
    simp [B,hq]
  rw [he]
  exact (rank_mul_le_left A B).trans (A.rank_le_card_width.trans (by simp [Nat.mul_assoc]))

/-- The second party sends the address. The first replies with its address
and selected letter, after which the second party sends the output bit. -/
theorem computes (m : ℕ) {D : Type} [Fintype D] [Nonempty D] (H : D → D → Bool) :
    Computes (table m H) (2 * height m + height (Fintype.card D) + 1) := by
  cases isEmpty_or_nonempty (Fin m) with
  | inl he => exact ⟨.leaf false, funext fun x => isEmptyElim x.1, Nat.zero_le _⟩
  | inr he =>
    have ha : Fintype.card (Fin m) ≤ 2 ^ height m := by
      rw [Fintype.card_fin]
      exact (lt_two_height m).le
    have hb : Fintype.card (Fin m × D) ≤ 2 ^ (height m + height (Fintype.card D)) := by
      rw [Fintype.card_prod,pow_add]
      exact Nat.mul_le_mul ha (lt_two_height _).le
    choose P hp ep using fun q : Fin m =>
      sendLeft hb (fun x : Input m D => (x.1,x.2 q))
        (fun t => Protocol.sendRight (fun y : Input m D => H t.2 (y.2 t.1)) Protocol.leaf)
        (d := 1) (fun _ => le_rfl)
    obtain ⟨Q,hq,eq⟩ := sendRight ha (fun y : Input m D => y.1) P hp
    refine ⟨Q,funext fun x => funext fun y => ?_,by omega⟩
    rw [eq,ep]
    rfl

theorem comm_le (m : ℕ) {D : Type} [Fintype D] [Nonempty D] (H : D → D → Bool) :
    detCommComplexity (table m H) ≤ 2 * height m + height (Fintype.card D) + 1 :=
  (computes m H).cost_le

open Paths

/-- Inner product modulo two, including the empty string. -/
def parity (d : ℕ) (x y : Bits d) : Bool :=
  decide (#(univ.filter fun k => x k && y k) % 2 = 1)

theorem signed_parity (d : ℕ) : signed (parity d) = Charts.walsh d := by
  ext i j
  simp only [signed,Matrix.of_apply,parity,decide_eq_true_eq,Charts.walsh,character,phase]
  rw [← prod_filter,prod_const]
  rcases Nat.mod_two_eq_zero_or_one (#(univ.filter fun k => i k && j k)) with h | h
  · rw [h,ite_eq_right (by decide)]
    exact (Nat.even_iff.mpr h).neg_one_pow.symm
  rw [ite_eq_left h]
  exact (Nat.odd_iff.mpr h).neg_one_pow.symm

theorem parity_orthogonal (d : ℕ) (i j : Bits d) :
    ∑ y, signed (parity d) i y * signed (parity d) j y =
      if i = j then (Fintype.card (Bits d) : ℝ) else 0 := by
  rw [signed_parity]
  have h := congrArg (fun A : Matrix (Bits d) (Bits d) ℝ => A i j) (Charts.walsh_gram d)
  simpa [Matrix.mul_apply,Matrix.one_apply,Bits,Word,Fintype.card_fun] using h

end LogRank.SlotTable
