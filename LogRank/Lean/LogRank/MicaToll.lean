module

public import LogRank.MicaPacket
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A finite progress budget independent of the dimension and number of available new directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I H J T X : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype T]
    {A B C D P Q : Matrix I I ℝ} {U : Matrix I H ℝ} {V : Matrix I J ℝ}
    {v w : I → ℝ} {n m d k : ℕ} {a b c t R ε : ℝ}

theorem toll {x y : ℝ} (hx : 0 < x) (hb : 0 ≤ b) (h₁ : 2*b ≤ 1)
    (h : x + 2*b*x ≤ y) : log x + b ≤ log y := by
  have ht : 0 < 1+2*b := by positivity
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [log_inv] at hh
  have hf := (inv_le_iff_one_le_mul₀ ht).mpr (show 1 ≤ (1-b)*(1+2*b) by
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hb])
  have hz : x*(1+2*b) ≤ y := by linarith only [h]
  have hq := log_le_log (mul_pos hx ht) hz
  rw [log_mul hx.ne' ht.ne'] at hq
  linarith only [hq,hh,hf]

theorem toll_sum {f g : T → ℝ} (j : T) (hp : ∀ i, 0 < f i)
    (hb : 0 ≤ b) (h₁ : 2*b ≤ 1) (h : ∀ i, f i ≤ g i)
    (hj : f j + 2*b*f j ≤ g j) (ε : ℝ) :
    (∑ i, (log (f i) - log ε)) + b ≤ ∑ i, (log (g i) - log ε) := by
  rw [← le_sub_iff_add_le',← Finset.sum_sub_distrib]
  have he := single_le_sum
    (f := fun i => (log (g i)-log ε) - (log (f i)-log ε))
    (fun i _ => sub_nonneg.mpr (sub_le_sub (log_le_log (hp i) (h i)) le_rfl))
    (mem_univ j)
  exact le_trans (by linarith only [toll (hp j) hb h₁ hj]) he

theorem gain_toll {x y l : ℝ} (hN : 0 < (n:ℝ)) (ht : 0 < t)
    (h : 4 * b * t * x ≤ (n:ℝ) * a * l)
    (hy : x + a/(2*t)*l ≤ y) :
    x + 2*(b/(n:ℝ))*x ≤ y := by
  apply le_trans _ hy
  apply add_le_add le_rfl
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_div_iff₀ hN (mul_pos zero_lt_two ht)]
  linarith only [h]

end LogRank.Mica
