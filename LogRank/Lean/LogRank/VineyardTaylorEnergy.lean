module

public import LogRank.VineyardTaylorBase

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Real Compression Square
open scoped Classical

variable {I J : Type} [Fintype I] {m n D : ℕ} {a : I → ℝ}

namespace Taylor

theorem combine {x y : I → ℝ} {r s e : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : 0 ≤ e)
    (hx : en x ≤ r^2 * e) (hy : en y ≤ s^2 * e) :
    en (x+y) ≤ (r+s)^2 * e := by
  have hu : x ⬝ᵥ y ≤ r*s*e := by
    apply le_of_sq_le_sq _ (by positivity)
    have hc : (x ⬝ᵥ y)^2 ≤ en x * en y := by
      rw [en_sum,en_sum]
      exact sum_mul_sq_le_sq_mul_sq univ x y
    exact (hc.trans (mul_le_mul hx hy (en_nn _) (by positivity))).trans_eq (by ring)
  unfold en at *
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm y x]
  linarith only [hx,hy,hu]

theorem under_en (ha : en a ≤ 1) (H : I → Series I) (n : ℕ) :
    en (under a H n) ≤ ∑ i, en (H i n) := by
  simp only [en_sum]
  rw [sum_comm (s := @univ I _)]
  refine sum_le_sum fun w _ => ?_
  have h : (∑ i, (-(a i))^2) ≤ 1 := by simpa only [en_sum,neg_sq] using ha
  exact (sum_mul_sq_le_sq_mul_sq univ (fun i => -(a i)) (fun i => H i n w)).trans
    (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) h)

theorem split_en (F : Tape I (m+1) → ℝ) :
    en F = ∑ i, en (fun w => F (Match.cons i w)) := by
  simp only [en_sum]
  exact Match.sum_cons _

theorem block_en (ha : en a ≤ 1) (F : Tape I m → ℝ) (n : ℕ) :
    en (block a F n) ≤ (m.choose n:ℝ)^2 * en F := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp only [Nat.choose_zero_right,Nat.cast_one,one_pow,one_mul]; exact le_rfl
    | succ n =>
      rw [block_zero (by omega)]
      simp [en]
  | succ m ih =>
    let H := fun i => block a (fun w => F (Match.cons i w))
    have hb (k : ℕ) : ∑ i, en (H i k) ≤ (m.choose k:ℝ)^2 * en F := by
      rw [split_en F,mul_sum]
      exact sum_le_sum fun i _ => ih _ k
    rw [block]
    cases n with
    | zero =>
      have h := (under_en ha H 0).trans (hb 0)
      simpa only [step,Nat.choose_zero_right,H] using h
    | succ n =>
      rw [step,Nat.choose,Nat.cast_add]
      refine combine (Nat.cast_nonneg _) (Nat.cast_nonneg _) (en_nn F) ?_
        ((under_en ha H _).trans (hb (n+1)))
      rw [split_en]
      simpa only [Match.cons_zero,Match.tail_cons] using hb n

end Taylor

end LogRank.Vineyard
