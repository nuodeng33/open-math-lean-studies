module

public import LogRank.ArcPrice
public import LogRank.ArcSpace

/-! The gain from a slot outside the target projection pays for the lower pace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s n m j N : ℕ}
    {f v : Coef Z d} {t r δ η X A ρ : ℝ} {G H J P : Op Z d} {B : Bi Z d}


def gap (d h : ℕ) := Real.sqrt ((h:ℝ)/d)

theorem gap_pos (hp : 1 ≤ h) (hd : h ≤ d) : 0 < gap d h := by
  have hu : 0 < d := by omega
  have hw : 0 < h := hp
  unfold gap
  positivity

theorem gap_small (hd : h ≤ d) : gap d h ≤ 1 :=
  (Real.sqrt_le_iff.mpr ⟨by norm_num,by
    rw [one_pow]
    exact div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity)⟩)

theorem gap_cancel (hp : 1 ≤ h) (hd : h ≤ d) :
    gap d h ^ 2 * (d:ℝ) = h := by
  have hu : 0 < d := by omega
  rw [gap,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]

theorem gap_reverse (hp : 1 ≤ h) (hd : h ≤ d) :
    (gap d h)⁻¹ ^ 2 * (h:ℝ) ≤ d := by
  rw [inv_pow,← gap_cancel hp hd,inv_mul_cancel_left₀
    (pow_pos (gap_pos hp hd) 2).ne']

private theorem charge (hh : h ≤ k) (hk : k ≤ d) (hr : 0 ≤ r) :
    mixedCoef r k h * h.factorial ≤ ((d:ℝ)^2*r)^h := by
  have h₀ : (k.descFactorial h:ℝ) ≤ (d:ℝ)^h := by
    exact_mod_cast (Nat.descFactorial_le_pow k h).trans (Nat.pow_le_pow_left hk _)
  have he : ((k-h).factorial:ℝ) * k.descFactorial h = k.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hh
  apply le_trans _ (show (k.descFactorial h:ℝ)^2*r^h ≤ ((d:ℝ)^2*r)^h from by
    rw [mul_pow (↑d ^ 2 : ℝ) r,← pow_mul,Nat.mul_comm 2 h,pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₀ _) (by positivity))
  rw [mixedCoef,← he]
  have h₁ : 0 < (h.factorial:ℝ) := by positivity
  have h₂ : 0 < ((k-h).factorial:ℝ) := by positivity
  exact le_of_eq (by field_simp)

private theorem within (hr : (2:ℝ)^128*(d:ℝ)^3 ≤ r^2) :
    16777216*(((d:ℝ)^2*r)^2*d^2*(64*(4*(65536*gap d h^2)))*((2:ℝ)^40)) ≤
      ((d:ℝ)^2*r^4)*(h:ℝ)/4 := by
  have he : gap d h ^ 2 * (d:ℝ) ≤ h := by
    rw [gap,Real.sq_sqrt (by positivity)]
    rcases eq_or_ne d 0 with hv|hv
    · rw [hv,Nat.cast_zero,mul_zero]
      positivity
    rw [div_mul_cancel₀ _ (by exact_mod_cast hv)]
  have hu : (2:ℝ)^90*d^3 ≤ r^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide : 90 ≤ 128))
      (by positivity)).trans hr
  have hx := mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (d:ℝ)^2*r^2))
    he (by positivity) (by positivity)
  linarith only [hx]

theorem budget (hp : 1 ≤ h) (hh : h ≤ k) (hk : k ≤ d)
    (hr : 0 ≤ r) (hr' : (2:ℝ)^128*(d:ℝ)^3 ≤ r^2) :
    (16777216:ℝ)^h * ((mixedCoef r k h)^2 * (d:ℝ)^(h+h) *
      (64*(4*(65536*gap d h^2))^h) * ((2:ℝ)^40)^h) ≤
        ((d:ℝ)^2*r^4)^h := by
  have h₁ : 0 < (h.factorial:ℝ) := by positivity
  have h₂ : 0 ≤ mixedCoef r k h := by unfold mixedCoef; positivity
  have h₃ : (h:ℝ)^h ≤ 4^h * (h.factorial:ℝ)^2 := by
    have hc := show (h:ℝ)^h ≤ 4^h * h.factorial by exact_mod_cast FourTree.factorial_price h
    exact hc.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (by
      exact_mod_cast Nat.factorial_pos h) (by decide)) (by positivity))
  apply le_of_mul_le_mul_right _ (pow_pos h₁ 2)
  have h₄ : 64 ≤ (64:ℝ)^h := le_self_pow₀ (by norm_num) (by omega)
  calc
    _ = (16777216:ℝ)^h * ((mixedCoef r k h * h.factorial)^2 * ((d:ℝ)^2)^h *
        (64*(4*(65536*gap d h^2))^h) * ((2:ℝ)^40)^h) := by
        rw [← pow_mul (d:ℝ) 2 h,show 2*h=h+h by omega]
        ring
    _ ≤ (16777216 * (((d:ℝ)^2*r)^2*d^2*(64*(4*(65536*gap d h^2)))*((2:ℝ)^40)))^h := by
        rw [mul_pow 16777216,mul_pow _ ((2:ℝ)^40),mul_pow _ (64*_),mul_pow _ ((d:ℝ)^2),
          mul_pow 64,← pow_mul ((d:ℝ)^2*r),Nat.mul_comm 2 h,pow_mul]
        gcongr
        exact charge hh hk hr
    _ ≤ (((d:ℝ)^2*r^4)*(h:ℝ)/4)^h :=
        pow_le_pow_left₀ (by positivity) (within hr') _
    _ ≤ _ := by
        rw [div_pow,mul_pow _ (h:ℝ),div_le_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ ((d:ℝ)^2*r^4)^h)).trans_eq
          (by ring)

end LogRank.Square.Fast.Arc
