module

public import LogRank.PrecisionRadix
public import LogRank.SlopeEnergy

/-! The row envelope grows just fast enough for the next scale to fit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Precision

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000


def radius (B : ℕ) (c : ℝ) (t : ℕ) := (B:ℝ)^4502*(c^6016)^t

theorem inject (h : Settings p s B k c) (hL : Radix p B L)
    (hr : 7710*a*p ≤ 120*(4500*p+6*t)) :
    ((2*k:ℕ):ℝ)*(MatchScale.cutScale 1920 (L^a))^2 ≤ radius B c t := by
  have hb := h.toParameters.small
  have h₂ : (2:ℝ)^2 ≤ B := by exact_mod_cast (show 4 ≤ B by omega)
  have hk : 2*k ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by have := h.many;omega)) h.count
  rw [MatchScale.cutScale,mul_pow,Nat.cast_pow,← pow_mul,← pow_mul]
  apply le_trans (mul_le_mul (Nat.cast_le.mpr hk)
    (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity) (by positivity))
  have he : (L:ℝ)^120 = B := by exact_mod_cast hL.power
  have hc := h.one
  apply le_of_pow_le_pow_left₀ (by decide : 120 ≠ 0) (by unfold radius;positivity)
  rw [mul_pow,mul_pow,← pow_mul (L:ℝ),Nat.mul_comm _ 120,pow_mul (L:ℝ),he]
  rw [radius,h.base]
  simp only [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ hc
  linarith only [hr,Nat.zero_le t]

theorem last (h : Settings p s B k c) (ht : t ≤ 5809*p) : radius B c t ≤ (B:ℝ)^39450 := by
  rw [radius,h.base,← pow_mul,← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ h.one (by omega)

variable [Fintype Z] [Fintype V] {z : X → Z → ℝ} {z' : X → V → ℝ}

theorem lift_price (h : Settings p s B k c) (hL : Radix p B L)
    (hr : 7710*a*p ≤ 120*(4500*p+6*t))
    (hz : ∀ x, en (z x) ≤ radius B c t)
    (hl : ∀ x, en (z' x) ≤ ((1+(2*(k:ℝ))⁻¹)^2)^(2*k) *
      (en (z x)+(↑(2*k):ℝ)*(MatchScale.cutScale 1920 (L^a))^2)) (x : X) :
    en (up k c z' x) ≤ radius B c (t+1) := by
  have hc := h.one
  change en (c • ((2*(k:ℝ))^2 • (c^1002 • z' x))) ≤ _
  rw [Square.en_factor,Square.en_factor,Square.en_factor]
  have hh := (hl x).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hz x) (inject h hL hr)) (by positivity))
  rw [← two_mul,← mul_assoc] at hh
  have hp : 0 ≤ radius B c t := by unfold radius;positivity
  have ht := hh.trans (mul_le_mul_of_nonneg_right (scaled h) hp)
  have hk := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h.probe 2) 2
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul hk (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (en_nn _)) (sq_nonneg _)) (sq_nonneg _)).trans
  rw [radius,radius,pow_succ _ t]
  calc
    _ = (B:ℝ)^4502*(c^6016)^t * c^6011 := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hc (by decide : 6011 ≤ 6016)) (by positivity)) (by positivity)

end LogRank.Precision
