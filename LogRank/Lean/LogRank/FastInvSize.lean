module

public import LogRank.FastInvRates

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k s : ℕ} {a : ℝ} {H : Op Z d} {f : Coef Z d}

theorem fac_one (s : ℕ) : 1 ≤ (s.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos s

theorem fac_le (hs : s ≤ k) (hk : k ≤ d) : (s.factorial:ℝ) ≤ radix d ^ k := by
  have hb : (s:ℝ) ≤ radix d := (Nat.cast_le.mpr (hs.trans hk)).trans (radix_self d)
  exact (show (s.factorial:ℝ) ≤ (s:ℝ)^s by exact_mod_cast Nat.factorial_le_pow s).trans
    ((pow_le_pow_left₀ (by positivity) hb _).trans (pow_le_pow_right₀ (radix_ge d) hs))

theorem lead_le (k : ℕ) : leadCoef k ^ 2 ≤ 1 := by
  have he : ((k+k).choose k:ℝ) * k.factorial * k.factorial = (k+k).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k k
  have hc : (1:ℝ) ≤ (k+k).choose k := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  have hs : leadCoef k ≤ 1 := by
    rw [leadCoef,div_le_iff₀ (by positivity),one_mul,← he, mul_assoc,sq]
    exact le_mul_of_one_le_left (by positivity) hc
  exact pow_le_one₀ (by unfold leadCoef; positivity) hs

theorem lift_en_bound (hk : k ≤ d) (ha : 0 ≤ a)
    (hf : ∀ s ≤ k, en (read H f s) ≤ a) :
    en (liftT (speed d) H f k) ≤ radix d ^ (23*k) * a := by
  let t := fun s => speed d ^ s * ((k-s).factorial:ℝ)
  have ht (s : ℕ) (hs : s ≤ k) : t s ≤ radix d ^ (11*k) := by
    apply (mul_le_mul (pow_le_pow_right₀ (speed_ge d) hs) (fac_le (Nat.sub_le k s) hk)
      (by positivity) (by have := speed_pos d; positivity)).trans_eq
    unfold speed
    rw [← pow_mul,← pow_add]
    congr 1
    omega
  change en (band t H f k) ≤ _
  rw [band_en]
  have hb : ∑ s ∈ range (k+1), (k.choose s:ℝ) = 2^k := by exact_mod_cast Nat.sum_range_choose k
  have hs := speed_pos d
  have hm (s : ℕ) (hh : s ∈ range (k+1)) :
      (k.choose s:ℝ) * ((t s)^2 * en (read H f s)) ≤
      (k.choose s:ℝ) * ((radix d ^ (11*k))^2 * a) := by
    have hsk : s ≤ k := Nat.le_of_lt_succ (mem_range.mp hh)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (by unfold t; positivity) (ht s hsk) 2)
        (hf s hsk) (en_nn _) (sq_nonneg _)) (by positivity)
  apply (sum_le_sum hm).trans
  rw [← sum_mul,hb,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ha
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (radix_two d) k)
    (sq_nonneg _)).trans_eq
  rw [← pow_mul,← pow_add]
  congr 1
  omega

theorem lift_en_lower (hs : s ≤ k) (H : Op Z d) (f : Coef Z d) :
    en (read H f s) ≤ en (liftT (speed d) H f k) := by
  let t := fun j => speed d ^ j * ((k-j).factorial:ℝ)
  have ht : 1 ≤ t s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (speed_ge d)) (fac_one _)
  have hc : (1:ℝ) ≤ k.choose s := by exact_mod_cast Nat.choose_pos hs
  change _ ≤ en (band t H f k)
  rw [band_en]
  refine le_trans ?_ (single_le_sum (f := fun j => (k.choose j:ℝ) * (t j ^ 2 * en (read H f j)))
    (fun j _ => mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (en_nn _)))
    (mem_range.mpr (Nat.lt_succ_of_le hs)))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (en_nn _) (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ ht))

theorem read_budget (hs : s ≤ d) (hh : Moment.Contractive H) (f : Coef Z d) :
    en (read H f s) ≤ radix d ^ (2*d) * en f := by
  have h := (Nat.cast_le.mpr hs).trans (radix_self d)
  apply (read_grade hh f s).trans
  rw [en_sum,en_sum,mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [dilate,mul_pow,pow_mul']
  have hp : (s:ℝ)^w.val.length ≤ radix d ^ d :=
    (pow_le_pow_left₀ (by positivity) h _).trans (pow_le_pow_right₀ (radix_ge d) w.property)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp _) (sq_nonneg _)

end LogRank.Square.Fast
