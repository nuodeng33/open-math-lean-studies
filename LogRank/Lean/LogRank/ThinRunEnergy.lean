module

public import LogRank.ThinRunFit
public import LogRank.WeightTollShift
public import LogRank.WeightTollEnergy
public import LogRank.SlopeEnergy

/-! The accumulated charge pays the weight damping without a per-round factor B. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ThinRun

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
open Slope
open QuadraticScale (gain powers unscale price)
open WeightToll (bill grow)
open Precision (Radix)
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K L : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

def radius (B : ℕ) (c : ℝ) (t : ℕ) := (B:ℝ)^682*(c^4009)^t

theorem old_inject (h : Settings p s B k c) (hL : Radix p B L)
    (hr : 7710000*a*p ≤ 120*(678000*p+4009*t)) :
    ((2*k:ℕ):ℝ)*(MatchScale.cutScale 1920 (L^a))^2 ≤ (B:ℝ)^680*(c^4009)^t := by
  have hb := h.toParameters.small
  have h₂ : (2:ℝ)^2 ≤ B := by exact_mod_cast (show 4 ≤ B by omega)
  have hk : 2*k ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by have := h.many;omega)) h.count
  rw [MatchScale.cutScale,mul_pow,Nat.cast_pow,← pow_mul,← pow_mul]
  apply le_trans (mul_le_mul (Nat.cast_le.mpr hk)
    (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity) (by positivity))
  have he : (L:ℝ)^120 = B := by exact_mod_cast hL.power
  have hc := h.one
  apply le_of_pow_le_pow_left₀ (by decide : 120 ≠ 0) (by positivity)
  rw [mul_pow,mul_pow,← pow_mul (L:ℝ),Nat.mul_comm _ 120,pow_mul (L:ℝ),he]
  rw [h.base]
  simp only [← pow_mul,← pow_add]
  apply pow_le_pow_right₀ hc
  linarith only [hr,Nat.zero_le t]

theorem inject (h : Settings p s B k c) (hL : Radix p B L)
    (hr : 7710000*a*p ≤ 120*(678000*p+4009*t)) :
    ((2*k:ℕ):ℝ)*((B:ℝ)*MatchScale.cutScale 1920 (L^a))^2 ≤ radius B c t := by
  rw [mul_pow,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (old_inject h hL hr) (sq_nonneg (B:ℝ))).trans_eq
  rw [radius,← mul_assoc,← pow_add]

theorem last (h : Settings p s B k c) (ht : t ≤ 7989*p) : radius B c t ≤ (B:ℝ)^32712 := by
  rw [radius,h.base,← pow_mul,← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ h.one (by omega)

variable [Fintype Z] [Fintype V] {z : X → Z → ℝ} {z' : X → V → ℝ}

variable {w : Z → ℕ} {u : V → ℕ}

theorem lift_price (hg : 1 ≤ G) (h : Settings p s B k c) (hL : Radix p B L)
    (hr : 7710000*a*p ≤ 120*(678000*p+4009*t))
    (hz : ∀ x, en (bill B G w (z x)) ≤ radius B c t)
    (hl : ∀ x, en (bill B (2*G) u (z' x)) ≤ ((1+(2*(k:ℝ))⁻¹)^2)^(2*k) *
      (en (bill B (2*G) w (z x))+(↑(2*k):ℝ)*((B:ℝ)*MatchScale.cutScale 1920 (L^a))^2)) (x : X) :
    en (bill B (65536*G) u (updated B G k u c z' x)) ≤ radius B c (t+1) := by
  have hc := h.one
  rw [updated,Square.inflate,Pi.smul_apply,Pi.smul_apply]
  apply (WeightToll.shift h.toParameters.lo hg u _ c).trans
  rw [WeightToll.bond,WeightToll.bond,Square.en_factor,Square.en_factor]
  have hh := (hl x).trans (mul_le_mul_of_nonneg_left
    (add_le_add ((WeightToll.relax h.toParameters.lo hg _ _).trans (hz x)) (inject h hL hr)) (by positivity))
  rw [← two_mul,← mul_assoc] at hh
  have hp : 0 ≤ radius B c t := by unfold radius;positivity
  have ht := hh.trans (mul_le_mul_of_nonneg_right (scaled h) hp)
  have hk := pow_le_pow_left₀ (by positivity) h.probe 2
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul hk (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (en_nn _)) (sq_nonneg _)) (sq_nonneg _)).trans
  rw [radius,radius,pow_succ _ t]
  exact le_of_eq (by ring)

end LogRank.ThinRun
