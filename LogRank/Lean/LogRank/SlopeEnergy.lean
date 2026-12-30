module

public import LogRank.SlopeWidth

/-! Every newly injected coordinate fits under the same growing squared radius. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slope

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool} {c : ℝ}
set_option exponentiation.threshold 66000

def energy (B : ℕ) (c : ℝ) (t : ℕ) := (B:ℝ)^6722*(c^6016)^t

theorem inject (h : Settings p s B k c) (hr : 96*a*p ≤ 6720*p+6*t) :
    ((2*k:ℕ):ℝ)*(Jet.SharpCross.cutScale ((B^a)^16))^2 ≤ energy B c t := by
  have hb := h.toParameters.small
  have h₂ : (2:ℝ)^2 ≤ B := by exact_mod_cast (show 4 ≤ B by omega)
  have hk : 2*k ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by have := h.many;omega)) h.count
  rw [Jet.SharpCross.cutScale,mul_pow,Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul,← pow_mul]
  apply le_trans (mul_le_mul (Nat.cast_le.mpr hk)
    (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity) (by positivity))
  rw [← pow_succ',← pow_succ',energy,h.base,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  apply pow_le_pow_right₀ h.one
  have he : 1000*p*(a*(16*(3*2))+1+1) = (96*a*p)*1000+2000*p := by ring
  omega

theorem last (h : Settings p s B k c) (ht : t ≤ 8001*p) : energy B c t ≤ (B:ℝ)^54862 := by
  rw [energy,h.base,← pow_mul,← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ h.one (by omega)

theorem scaled (h : Settings p s B k c) :
    ((1+(2*(k:ℝ))⁻¹)^2)^(2*k)*2 ≤ c := by
  rw [← pow_mul,Nat.mul_comm 2 (2*k),pow_mul]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (budget_beta h.order) 2) (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_trans (by norm_num) h.floor

variable [Fintype Z] [Fintype V] {z : X → Z → ℝ} {z' : X → V → ℝ}

theorem lift_price (h : Settings p s B k c) (hr : 96*a*p ≤ 6720*p+6*t)
    (hz : ∀ x, en (z x) ≤ energy B c t)
    (hl : ∀ x, en (z' x) ≤ ((1+(2*(k:ℝ))⁻¹)^2)^(2*k) *
      (en (z x)+(↑(2*k):ℝ)*(Jet.SharpCross.cutScale ((B^a)^16))^2)) (x : X) :
    en (up k c z' x) ≤ energy B c (t+1) := by
  have hc := h.one
  change en (c • ((2*(k:ℝ))^2 • (c^1002 • z' x))) ≤ _
  rw [Square.en_factor,Square.en_factor,Square.en_factor]
  have hh := (hl x).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hz x) (inject h hr)) (by positivity))
  rw [← two_mul,← mul_assoc] at hh
  have hp : 0 ≤ energy B c t := by unfold energy;positivity
  have ht := hh.trans (mul_le_mul_of_nonneg_right (scaled h) hp)
  have hk := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h.probe 2) 2
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul hk (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (en_nn _)) (sq_nonneg _)) (sq_nonneg _)).trans
  rw [energy,energy,pow_succ _ t]
  calc
    _ = (B:ℝ)^6722*(c^6016)^t * c^6011 := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hc (by decide : 6011 ≤ 6016)) (by positivity)) (by positivity)

end LogRank.Slope
