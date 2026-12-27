module

public import TR03.ClipSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integer-size and clipped mass consequences of the counting bound. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Clip
open Matrix Finset
variable {ι : Type} [Fintype ι] {l : ι → ℝ} {k : ℕ}

variable {q : ℕ} {τ : ℝ}

theorem miss_cost (hl : Positive l) (hk : k < Fintype.card ι)
    (hq : (q:ℝ) * rho univ k l ≤ ((d k:ℝ)+1) * τ)
    (hτ : rho univ k l ≤ τ) :
    1048576 * ((max q (d k) : ℕ) : ℝ) * b k l ≤ 2*τ := by
  have ht := (rho_pos (s := univ) hl (by rwa [card_univ] : k < (univ : Finset ι).card)).le
  have hp : (max q (d k) : ℝ) * rho univ k l ≤ 2*(d k:ℝ)*τ := by
    rcases le_total (q:ℝ) (d k:ℝ) with h | h
    · rw [max_eq_right h]
      linarith only [mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg (α := ℝ) (d k)),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) (d k)) (ht.trans hτ)]
    rw [max_eq_left h]
    have hd : ((d k:ℝ)+1) ≤ 2*(d k:ℝ) := by
      exact_mod_cast (show d k + 1 ≤ 2*d k by have := d_pos k; omega)
    exact hq.trans (mul_le_mul_of_nonneg_right hd (ht.trans hτ))
  rw [← scale k] at hp
  rw [Nat.cast_max]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast d_pos k : (0:ℝ) < d k)
  linarith only [hp]

theorem q_small (hl : Positive l) (hk : k < Fintype.card ι)
    (hp : 1048576 * ((max q (d k) : ℕ) : ℝ) * b k l ≤ 2*τ)
    (hx : τ ≤ (k:ℝ) * b k l) : 4*q ≤ k := by
  have hq : (q:ℝ) ≤ ((max q (d k) : ℕ) : ℝ) := by exact_mod_cast le_max_left q (d k)
  have hb := b_pos hl hk
  suffices (4:ℝ)*q ≤ k by exact_mod_cast this
  apply le_of_mul_le_mul_right _ hb
  linarith only [hp,hx,mul_le_mul_of_nonneg_right hq hb.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hb.le]

theorem mass (hl : Positive l) (hk : k < Fintype.card ι)
    (hp : 1048576 * ((max q (d k) : ℕ) : ℝ) * b k l ≤ 2*τ) :
    2^18 * ((max q (d k) : ℕ) : ℝ) * b k l ≤
      τ - b k l * ((k:ℝ) * (τ / a k l) + q) := by
  have hq : (q:ℝ) ≤ ((max q (d k) : ℕ) : ℝ) := by exact_mod_cast le_max_left q (d k)
  have hb := b_pos hl hk
  have ha := a_pos hl hk
  have ht : 0 ≤ τ := by
    have h0 : 0 ≤ 1048576 * ((max q (d k) : ℕ) : ℝ) * b k l := by positivity
    linarith only [hp,h0]
  have h₁ := mul_le_mul_of_nonneg_right (budget hl hk) (div_nonneg ht ha.le)
  rw [mul_div_cancel₀ _ ha.ne'] at h₁
  linarith only [h₁,hp,ht,mul_le_mul_of_nonneg_right hq hb.le]

end TR03.Clip
