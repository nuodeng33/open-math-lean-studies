module

public import LogRank.ArcSurcharge
public import LogRank.ArcTaylor
public import LogRank.ArcSeries

/-! Two extra marks pay for a change between nested projections. -/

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


variable {u Y W E : ℝ}

theorem term_budget (hp : 1 ≤ h) (hd : h+2*n ≤ d) (hs : s ≤ d)
    (hr : 0 ≤ r) (hr' : (2:ℝ)^64*(d:ℝ)^3 ≤ r^2) (hu : 1 ≤ u) (hu' : u^2*h ≤ (d:ℝ))
    (hX : 0 ≤ X) (hW : 0 ≤ W)
    (hy : Y ≤ (d:ℝ)^(4*n)*E)
    (he : E ≤ max 1 (u/nextGain d h n)^(4*h)*(16/nextGain d h n)^(4*n)*W)
    (hw : ((d:ℝ)^2*r^4)^(h+2*n)*W ≤ 65536^(h+2*n)*X) :
    16^n * (((d:ℝ)^2*r^4)^h * ((theta r s n)^4*Y)) ≤ (2:ℝ)^(32*h)*X := by
  let D := (d:ℝ)^2*r^4
  have hD : 0 < D := by
    have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have h₂ : 0 < r^2 := lt_of_lt_of_le (by positivity) hr'
    unfold D
    rw [show (4:ℕ)=2*2 from rfl,pow_mul]
    exact mul_pos (pow_pos hd₀ _) (pow_pos h₂ _)
  have hv := gain_one hp hd
  have hz := he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (gain_ratio hp hd hu hu') (by positivity)) hW)
  have hb := hy.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  let b := 16^n * (theta r s n)^4 * (d:ℝ)^(4*n) *
    (2^(8*n) * (16/nextGain d h n)^(4*n))
  apply le_of_mul_le_mul_right _ (pow_pos hD (2*n))
  calc
    _ ≤ b * (D^(h+2*n)*W) := by
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
          (by positivity)) (by positivity)) (pow_pos hD _).le)
      unfold b D
      rw [pow_add]
      exact le_of_eq (by ring)
    _ ≤ b*(65536^(h+2*n)*X) := mul_le_mul_of_nonneg_left hw (by unfold b;positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (taylor_budget hp hd hs hr hr') hX).trans_eq
        (by unfold D; ring)

end LogRank.Square.Fast.Arc
