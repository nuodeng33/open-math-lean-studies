module

public import LogRank.DoubleWeightLower

/-! Estimating the doubled lift before summing the binomial weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {s k d : ℕ} {H : Op Z d} {f : Coef Z d} {a : ℝ}

theorem rate_bound (hd : 1 ≤ d) :
    rate d ≤ (2:ℝ)^19 * d * (d:ℝ)^2 := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith : (d:ℝ)+1 ≤ 2*d) 3) (by norm_num : (0:ℝ) ≤ 65536)).trans_eq (by ring)

theorem band_price (hd : 1 ≤ d) (hs : s ≤ d) :
    rate d ^ s * ((d-s).factorial:ℝ) ≤
      ((2:ℝ)^(21*d) * d.factorial) * ((d:ℝ)^2)^s := by
  have hfac : (d:ℝ)^s * ((d-s).factorial:ℝ) ≤ (2:ℝ)^(2*d) * d.factorial := by
    have h₁ : ((d-s).factorial:ℝ) ≤ (d:ℝ)^(d-s) :=
      (show ((d-s).factorial:ℝ) ≤ ((d-s:ℕ):ℝ)^(d-s) by
        exact_mod_cast Nat.factorial_le_pow (d-s)).trans
          (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.sub_le d s)) _)
    apply (mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ (d:ℝ)^s by positivity)).trans
    rw [← pow_add,Nat.add_sub_of_le hs,pow_mul]
    norm_num
    exact_mod_cast FourTree.factorial_price d
  have ht : ((2:ℝ)^19)^s ≤ (2:ℝ)^(19*d) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 19 hs)
  have hp : 0 ≤ rate d := by unfold rate; positivity
  calc
    _ ≤ ((2:ℝ)^19 * d * (d:ℝ)^2)^s * ((d-s).factorial:ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (rate_bound hd) s) (by positivity)
    _ = (((2:ℝ)^19)^s * ((d:ℝ)^s * ((d-s).factorial:ℝ))) * ((d:ℝ)^2)^s := by
      rw [mul_pow,mul_pow]; ring
    _ ≤ ((2:ℝ)^(19*d) * (2^(2*d) * d.factorial)) * ((d:ℝ)^2)^s :=
      mul_le_mul_of_nonneg_right (mul_le_mul ht hfac (by positivity) (by positivity))
        (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,show 19*d+2*d = 21*d by omega]

theorem lift_bound (hd : 1 ≤ d)
    (hq : ∀ s ≤ d, ((d:ℝ)^2)^(2*s)*en (read H f s) ≤ (2:ℝ)^(12*d)*a) :
    en (liftT (rate d) H f d) ≤ (2:ℝ)^(55*d) * (d.factorial:ℝ)^2 * a := by
  let t (s : ℕ) := rate d ^ s * ((d-s).factorial:ℝ)
  let C := (2:ℝ)^(21*d) * d.factorial
  have h (s : ℕ) (hs : s ∈ range (d+1)) :
      (d.choose s:ℝ) * (t s ^ 2 * en (read H f s)) ≤
      (d.choose s:ℝ) * (C^2 * (2^(12*d)*a)) := by
    have hsd : s ≤ d := Nat.le_of_lt_succ (mem_range.mp hs)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht : 0 ≤ t s := by unfold t rate; positivity
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ht (band_price hd hsd) 2) (en_nn _)).trans
    rw [mul_pow,← pow_mul ((d:ℝ)^2),Nat.mul_comm s 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq s hsd) (sq_nonneg C)
  change en (band t H f d) ≤ _
  rw [band_en]
  apply (sum_le_sum h).trans_eq
  have hb : (∑ s ∈ range (d+1), (d.choose s:ℝ)) = 2^d := by
    exact_mod_cast Nat.sum_range_choose d
  rw [← sum_mul,hb]
  unfold C
  rw [mul_pow,← pow_mul]
  have hpow : (2:ℝ)^(55*d) = 2^d * 2^(21*d*2) * 2^(12*d) := by
    rw [← pow_add,← pow_add,show d+21*d*2+12*d = 55*d by omega]
  rw [hpow]
  ring

theorem output_le (hd : 1 ≤ d) (hk : k+k=d) (ha : 0 ≤ a)
    (hq : ∀ s ≤ d, ((d:ℝ)^2)^(2*s)*en (read H (concat f f) s) ≤ (2:ℝ)^(12*d)*a) :
    sqMean d (output (rate d) H f k) ≤ allowance d * a := by
  unfold output
  rw [sqMean_smul]
  apply (mul_le_of_le_one_left (sqMean_nn _) (lead_le k)).trans
  rw [hk]
  apply (poly_le le_rfl _).trans
  apply (mul_le_mul_of_nonneg_left (lift_bound hd hq)
    (Nat.cast_nonneg d.factorial)).trans
  have ht : (2:ℝ)^(55*d) ≤ 2^(100*d) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold allowance
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ (d.factorial:ℝ)^3)) ha)
  exact le_of_eq (by ring)

end LogRank.Square.Fast.DoubleMark
