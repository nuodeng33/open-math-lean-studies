module

public import LogRank.SobolevLower
public import LogRank.DoubleWeight

/-! The cost of the weighted observation is now linear per leg. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}

open DoubleMark (allowance)
variable {a : ℝ}

theorem pace_bound (hd : 1 ≤ d) :
    pace d ≤ (2:ℝ)^22 * d * (d:ℝ) := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith : (d:ℝ)+1 ≤ 2*d) 2) (by norm_num : (0:ℝ) ≤ 1048576)).trans_eq (by ring)

theorem band_price (hd : 1 ≤ d) (hs : s ≤ d) :
    pace d ^ s * ((d-s).factorial:ℝ) ≤
      ((2:ℝ)^(24*d) * d.factorial) * (d:ℝ)^s := by
  have hfac : (d:ℝ)^s * ((d-s).factorial:ℝ) ≤ (2:ℝ)^(2*d) * d.factorial := by
    have h₁ : ((d-s).factorial:ℝ) ≤ (d:ℝ)^(d-s) :=
      (show ((d-s).factorial:ℝ) ≤ ((d-s:ℕ):ℝ)^(d-s) by
        exact_mod_cast Nat.factorial_le_pow (d-s)).trans
          (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.sub_le d s)) _)
    apply (mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ (d:ℝ)^s by positivity)).trans
    rw [← pow_add,Nat.add_sub_of_le hs,pow_mul]
    norm_num
    exact_mod_cast FourTree.factorial_price d
  have ht : ((2:ℝ)^22)^s ≤ (2:ℝ)^(22*d) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 22 hs)
  have hp : 0 ≤ pace d := by unfold pace; positivity
  calc
    _ ≤ ((2:ℝ)^22 * d * (d:ℝ))^s * ((d-s).factorial:ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (pace_bound hd) s) (by positivity)
    _ = (((2:ℝ)^22)^s * ((d:ℝ)^s * ((d-s).factorial:ℝ))) * (d:ℝ)^s := by
      rw [mul_pow,mul_pow]; ring
    _ ≤ ((2:ℝ)^(22*d) * (2^(2*d) * d.factorial)) * (d:ℝ)^s :=
      mul_le_mul_of_nonneg_right (mul_le_mul ht hfac (by positivity) (by positivity))
        (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,show 22*d+2*d = 24*d by omega]

theorem lift_bound (hd : 1 ≤ d)
    (hq : ∀ s ≤ d, (d:ℝ)^(2*s)*en (read H f s) ≤ (2:ℝ)^(12*d)*a) :
    en (liftT (pace d) H f d) ≤ (2:ℝ)^(61*d) * (d.factorial:ℝ)^2 * a := by
  let t (s : ℕ) := pace d ^ s * ((d-s).factorial:ℝ)
  let C := (2:ℝ)^(24*d) * d.factorial
  have h (s : ℕ) (hs : s ∈ range (d+1)) :
      (d.choose s:ℝ) * (t s ^ 2 * en (read H f s)) ≤
      (d.choose s:ℝ) * (C^2 * (2^(12*d)*a)) := by
    have hsd : s ≤ d := Nat.le_of_lt_succ (mem_range.mp hs)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht : 0 ≤ t s := by unfold t pace; positivity
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht (band_price hd hsd) 2) (en_nn _)).trans
    rw [mul_pow,← pow_mul (d:ℝ),Nat.mul_comm s 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq s hsd) (sq_nonneg C)
  change en (band t H f d) ≤ _
  rw [band_en]
  apply (sum_le_sum h).trans_eq
  have hb : (∑ s ∈ range (d+1), (d.choose s:ℝ)) = 2^d := by
    exact_mod_cast Nat.sum_range_choose d
  rw [← sum_mul,hb]
  unfold C
  rw [mul_pow,← pow_mul]
  have hpow : (2:ℝ)^(61*d) = 2^d * 2^(24*d*2) * 2^(12*d) := by
    rw [← pow_add,← pow_add,show d+24*d*2+12*d = 61*d by omega]
  rw [hpow]
  ring

theorem output_le (hd : 1 ≤ d) (hk : k+k=d) (ha : 0 ≤ a)
    (hq : ∀ s ≤ d, (d:ℝ)^(2*s)*en (read H (concat f f) s) ≤ (2:ℝ)^(12*d)*a) :
    sqMean d (output (pace d) H f k) ≤ allowance d * a := by
  unfold output
  rw [sqMean_smul]
  apply (mul_le_of_le_one_left (sqMean_nn _) (lead_le k)).trans
  rw [hk]
  apply (poly_le le_rfl _).trans
  apply (mul_le_mul_of_nonneg_left (lift_bound hd hq)
    (Nat.cast_nonneg d.factorial)).trans
  have ht : (2:ℝ)^(61*d) ≤ 2^(100*d) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold allowance
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ (d.factorial:ℝ)^3)) ha)
  exact le_of_eq (by ring)

end LogRank.Square.Fast.Sobolev
