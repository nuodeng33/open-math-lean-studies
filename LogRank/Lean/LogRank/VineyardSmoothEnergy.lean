module

public import LogRank.VineyardTaylorEnergy

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Real Compression Square
open scoped Classical

variable {I J : Type} [Fintype I] {m n D : ℕ} {a : I → ℝ}

namespace Taylor

private def weight (n m : ℕ) : ℝ := (m.choose n:ℝ)/2^m

private theorem weight_sum (D n : ℕ) :
    ∑ m ∈ range D, weight n m ≤ 2 := by
  induction D generalizing n with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ']
    cases n with
    | zero =>
      have hw (m : ℕ) : weight 0 (m+1) = weight 0 m / 2 := by
        simp only [weight,Nat.choose_zero_right,pow_succ]
        ring
      simp_rw [hw]
      rw [← sum_div,show weight 0 0 = 1 by simp [weight]]
      linarith only [ih 0]
    | succ n =>
      have hw (m : ℕ) :
          weight (n+1) (m+1) = (weight n m + weight (n+1) m) / 2 := by
        simp only [weight,Nat.choose,Nat.cast_add,pow_succ]
        ring
      simp_rw [hw]
      rw [← sum_div,sum_add_distrib,show weight (n+1) 0 = 0 by simp [weight]]
      linarith only [ih n,ih (n+1)]

private theorem weight_sq (D n : ℕ) :
    ∑ m ∈ range D, (weight n m)^2 ≤ 2 := by
  apply le_trans _ (weight_sum D n)
  refine sum_le_sum fun m _ => ?_
  have h : weight n m ≤ 1 := by
    unfold weight
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.choose_le_two_pow m n)
  rw [sq]
  exact mul_le_of_le_one_right (by unfold weight; positivity) h

private theorem norm_sum (s : Finset J) (B : J → I → ℝ) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hb : ∀ j, en (B j) ≤ (w j)^2) :
    en (∑ j ∈ s, B j) ≤ (∑ j ∈ s, w j)^2 := by
  induction s using Finset.induction_on with
  | empty => simp [en]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    simpa only [mul_one] using combine (x := B i) (y := ∑ j ∈ s, B j)
      (hw i) (sum_nonneg fun j (_ : j ∈ s) => hw j) zero_le_one
      (by simpa only [mul_one] using hb i) (by simpa only [mul_one] using ih)

theorem smooth_bound (ha : en a ≤ 1) (D : ℕ) (F : Series I) (n : ℕ) :
    en (shift D a F n) ≤ 2 * ∑ m ∈ range (D+1), (4:ℝ)^m * en (F m) := by
  let y := fun m : ℕ => (2:ℝ)^m * √(en (F m))
  have h := sum_mul_sq_le_sq_mul_sq (range (D+1)) (weight n) y
  apply le_trans _ (h.trans ((mul_le_mul_of_nonneg_right
    (weight_sq (D+1) n) (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_))
  · unfold shift
    refine norm_sum _ _ _ (fun m => by unfold weight y;positivity) (fun m => ?_)
    rw [show weight n m * y m = (m.choose n:ℝ)*√(en (F m)) by
      unfold y weight
      rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : (2:ℝ)^m ≠ 0)]]
    rw [mul_pow,Real.sq_sqrt (en_nn _)]
    exact block_en ha _ _
  · congr 1
    exact sum_congr rfl fun m _ => by
      rw [show y m = (2:ℝ)^m * √(en (F m)) by rfl,mul_pow,Real.sq_sqrt (en_nn _),
        ← pow_mul,Nat.mul_comm,pow_mul]
      norm_num

end Taylor

end LogRank.Vineyard
