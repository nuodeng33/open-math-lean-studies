module

public import LogRank.ArcReadCompare

/-! Bounds for the weighted lift at an arbitrary speed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k n m s : ℕ}
    {f : Coef Z d} {X A L : ℝ} {G H K : Op Z d} {B : Bi Z d}

variable {r C : ℝ}

private theorem fac_upper (hs : s ≤ k) :
    (k:ℝ)^s * ((k-s).factorial:ℝ) ≤ (2:ℝ)^(2*k) * k.factorial := by
  have h₁ : ((k-s).factorial:ℝ) ≤ (k:ℝ)^(k-s) :=
    (show ((k-s).factorial:ℝ) ≤ ((k-s:ℕ):ℝ)^(k-s) by
      exact_mod_cast Nat.factorial_le_pow (k-s)).trans
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.sub_le k s)) _)
  apply (mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ (k:ℝ)^s by positivity)).trans
  rw [← pow_add,Nat.add_sub_of_le hs,pow_mul]
  norm_num
  exact_mod_cast FourTree.factorial_price k

theorem band_upper (hc : 1 ≤ C) (hl : 1 ≤ L) (hr : 0 ≤ r)
    (hr' : r ≤ C*k*L) (hs : s ≤ k) :
    r^s * ((k-s).factorial:ℝ) ≤
      (C^k * ((2:ℝ)^(2*k)*k.factorial)) * L^s := by
  have hL := zero_le_one.trans hl
  have hC := zero_le_one.trans hc
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hr' s)
    (Nat.cast_nonneg (α := ℝ) (k-s).factorial)).trans
  rw [mul_pow,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ hc hs) (fac_upper hs) (by positivity)
      (by positivity)) (pow_nonneg hL _))
  exact le_of_eq (by ring)

theorem lift_upper (hc : 1 ≤ C) (hl : 1 ≤ L) (hr : 0 ≤ r)
    (hr' : r ≤ C*k*L)
    (hq : ∀ s ≤ k, L^(2*s) * en (read H f s) ≤ X) :
    en (liftT r H f k) ≤ (2:ℝ)^(5*k) * C^(2*k) * (k.factorial:ℝ)^2 * X := by
  let t (i : ℕ) := r^i * ((k-i).factorial:ℝ)
  let b := C^k * ((2:ℝ)^(2*k)*k.factorial)
  have h (s : ℕ) (hs : s ∈ range (k+1)) :
      (k.choose s:ℝ) * (t s ^ 2 * en (read H f s)) ≤ (k.choose s:ℝ) * (b^2 * X) := by
    have hsk : s ≤ k := Nat.le_of_lt_succ (mem_range.mp hs)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht : 0 ≤ t s := by unfold t; positivity
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht (band_upper hc hl hr hr' hsk) 2) (en_nn _)).trans
    rw [mul_pow,← pow_mul L,Nat.mul_comm s 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq s hsk) (sq_nonneg b)
  change en (band t H f k) ≤ _
  rw [band_en]
  apply (sum_le_sum h).trans_eq
  have hb : (∑ s ∈ range (k+1), (k.choose s:ℝ)) = 2^k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [← sum_mul,hb]
  unfold b
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,show k*2=2*k by omega,
    show 5*k=k+2*k*2 by omega,pow_add]
  ring

theorem lift_lower (hl : 1 ≤ L) (hr : k*L ≤ r)
    (hs : s ≤ k) (H : Op Z d) (f : Coef Z d) :
    L^(2*s) * (k.factorial:ℝ)^2 * en (read H f s) ≤ en (liftT r H f k) := by
  let t (j : ℕ) := r^j * ((k-j).factorial:ℝ)
  have hL := zero_le_one.trans hl
  have he : (k.descFactorial s:ℝ) ≤ (k:ℝ)^s := by
    exact_mod_cast Nat.descFactorial_le_pow k s
  have ht : L^s * (k.factorial:ℝ) ≤ t s := by
    have hf : ((k-s).factorial:ℝ) * k.descFactorial s = k.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial hs
    rw [← hf]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hr s) (by positivity : 0 ≤ ((k-s).factorial:ℝ)))
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((k-s).factorial:ℝ)))
      (pow_nonneg hL _)).trans_eq
    ring
  have hc : (1:ℝ) ≤ k.choose s := by exact_mod_cast Nat.choose_pos hs
  change _ ≤ en (band t H f k)
  rw [band_en]
  refine le_trans ?_ (single_le_sum (f := fun j => (k.choose j:ℝ) * (t j ^ 2 * en (read H f j)))
    (fun j _ => mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (en_nn _)))
    (mem_range.mpr (Nat.lt_succ_of_le hs)))
  rw [Nat.mul_comm 2 s,pow_mul,← mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2)
    (en_nn _)).trans (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (en_nn _)) hc)

end LogRank.Square.Fast.Arc
