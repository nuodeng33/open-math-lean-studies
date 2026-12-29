module

public import LogRank.EvasiveRank

/-! The real zero-one rank of any explicit protocol of positive depth b is at most $2^{b-1}$. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

omit [Fintype Y] in
theorem constant (a : Bool) :
    colors (fun (_ : X) (_ : Y) => a) ≤ 1 := by
  have h1 : (bitMatrix (fun (_ : X) (_ : Y) => true)).rank ≤ 1 :=
    rank_constant _ (b := 1) fun _ _ => rfl
  have h0 : (bitMatrix (fun (_ : X) (_ : Y) => false)).rank = 0 :=
    (bit_rank_zero _).mpr fun _ _ => rfl
  cases a
  · change _ + (bitMatrix (fun (_ : X) (_ : Y) => true)).rank ≤ 1
    rw [h0,zero_add]
    exact h1
  change _ + (bitMatrix (fun (_ : X) (_ : Y) => false)).rank ≤ 1
  rw [h0,add_zero]
  exact h1

theorem leaves (P : Protocol X Y) : colors P.eval ≤ 2^P.depth := by
  induction P with
  | leaf a => exact constant _
  | sendLeft p q ih =>
    refine (join p (fun t => (q t).eval)).trans ?_
    rw [Protocol.depth,pow_add,pow_one]
    have hs := (ih false).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_max_left (q false).depth (q true).depth))
    have ht := (ih true).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_max_right (q false).depth (q true).depth))
    omega
  | sendRight p q ih =>
    rw [← transpose]
    refine (join p (fun t => Function.swap (q t).eval)).trans ?_
    rw [transpose (q false).eval,transpose (q true).eval,Protocol.depth,pow_add,pow_one]
    have hs := (ih false).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_max_left (q false).depth (q true).depth))
    have ht := (ih true).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_max_right (q false).depth (q true).depth))
    omega

theorem total (hc : Computes f b) : colors f ≤ 2^b := by
  obtain ⟨P,rfl,hp⟩ := hc
  exact (leaves P).trans (Nat.pow_le_pow_right (by decide) hp)

end LogRank.Evasive
