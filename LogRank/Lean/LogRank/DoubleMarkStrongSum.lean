module

public import LogRank.DoubleMarkStrongTail

/-! The sum over positive shared orders costs at most four fifths
of the peak budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.DoubleMark.Strong

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}

theorem sum_shared {I : Type} [Fintype I] (F : ℕ → (I → ℂ) → ℂ) (hX : 0 ≤ X)
    (hc : ∀ j < k, (4096:ℝ)^(j+1) * sqMean d (F j) ≤ 3074*X) :
    5 * sqMean d (fun g => ∑ j ∈ range k, F j g) ≤ 4*X := by
  induction k generalizing X F with
  | zero =>
    simp only [range_zero,sum_empty,sqMean_zero,mul_zero]
    positivity
  | succ k ih =>
    let G := fun i => F (i+1)
    let Y := fun g => ∑ i ∈ range k, G i g
    have he (i) (hi : i < k) :
        (4096:ℝ)^(i+1) * sqMean d (G i) ≤ 3074*(X/4096) := by
      have h := hc (i+1) (by omega)
      rw [pow_succ' (4096:ℝ) (i+1)] at h
      unfold G
      linarith only [h]
    have hY : 5 * sqMean d Y ≤ 4*(X/4096) := ih G (by positivity) he
    have hz := hc 0 (by omega)
    rw [pow_one] at hz
    have hh := young (N := d) (by norm_num : (0:ℝ) ≤ 32) (F 0) Y
    rw [add_comm (F 0)] at hh
    have hsum : (fun g => ∑ i ∈ range (k+1), F i g) = Y+F 0 := by
      funext g
      exact sum_range_succ' (fun i => F i g) k
    rw [hsum]
    linarith only [hX,hY,hz,hh]

theorem tail_sum (hk : k+k = d) (hρ : 0 < ρ) (hρ' : ρ ≤ 128)
    (hv : central v) (hx : Caps v f k N ρ X)
    (hX : 0 ≤ X) (hN : energy (rate d) (1 : Op Z d) f k d ≤ ρ^N * X)
    (j : ℕ) (hj : j ≤ N) :
    5 * sqMean d (fun g =>
      ∑ h ∈ range k, coupon (rate d) 1 (stage v j) f k (h+1) g) ≤ 4*(ρ^j * X) := by
  apply sum_shared (fun h => coupon (rate d) 1 (stage v j) f k (h+1))
    (mul_nonneg (pow_nonneg hρ.le _) hX)
  intro i hi
  rw [← mul_assoc]
  exact coupon_tail (by omega) hi hk hρ hρ' hv hx hX hN j hj

end LogRank.Square.Fast.DoubleMark.Strong
