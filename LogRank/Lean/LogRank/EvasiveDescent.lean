module

public import LogRank.EvasiveAvoid

/-! Fractional rank descent internal to a single table, so the final obstruction is an actual restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


open Sparse

theorem descend {R : ℕ} (hh : 2 ≤ r) (hr : r ≤ R) (hm : R ≤ 2^n)
    (h : Below n (retain 8 r) d) : Below n r ((fee 8 n+height R)+d) := by
  intro X Y _ _ f hf hl
  apply (reduced_computes f).mp
  have hg := hf.reduce
  have hs := hg.strips ((reduced_rank f).le.trans hl) hh (hr.trans hm)
  have hc : 2^fee 8 n * (R+1) ≤ 2^(fee 8 n+height R) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (lt_two_height R)
  have hp : 2^(bitMatrix f).rank < 2^(R+1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  rcases hs with h₁|h₂
  · exact h₁.compute (Nat.two_pow_pos _) ((row_card f).trans_lt hp) hc _
      (fun S ht => h _ _ _ (hg.strip S) ht)
  exact (h₂.compute (Nat.two_pow_pos _) ((column_card f).trans_lt hp) hc _
    (fun S ht => h _ _ _ (hg.swap.strip S) ht)).swap

theorem recurse {R : ℕ} (hm : R ≤ 2^n) (hr : r ≤ R) (stop : r*7^t < 8^t) :
    Below n r (t*(fee 8 n+height R)+2) := by
  induction t generalizing r with
  | zero =>
    intro X Y _ _ f _ hf
    simp only [pow_zero,mul_one] at stop
    exact (computes_rank_succ f).weaken (by omega)
  | succ t ih =>
    by_cases hh : 2 ≤ r
    · have hx : 8*retain 8 r+r ≤ 8*r := (le_retain (by decide)).mp le_rfl
      have ht : retain 8 r * 7^t < 8^t := by
        apply Nat.lt_of_mul_lt_mul_left (a := 8)
        rw [← mul_assoc,← pow_succ']
        apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 8*retain 8 r ≤ r*7 by omega))
        rwa [mul_assoc,← pow_succ']
      rw [Nat.succ_mul,add_assoc,add_left_comm]
      exact descend hh hr hm (ih (by omega) ht)
    intro X Y _ _ f _ hf
    exact (computes_rank_succ f).weaken (by omega)

theorem bounded (hm : r ≤ 2^n) : Below n r (8*height r*(fee 8 n+height r)+2) := by
  apply recurse hm le_rfl
  rw [pow_mul,pow_mul]
  exact (Nat.mul_lt_mul_of_pos_right (lt_two_height _) (by positivity : 0 < ((7:ℕ)^8)^height r)).trans_le
    (by rw [← mul_pow];exact Nat.pow_le_pow_left (by decide) _)

end LogRank.Evasive
