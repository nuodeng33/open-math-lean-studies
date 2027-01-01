module

public import LogRank.PulseBase

/-! Rounding a sufficiently large real number down to an integral power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneScale

open Real
open scoped Classical
variable {d g K r e a b m : ℕ} {N : ℝ}


theorem step_le_two (ha : 2*a ≤ g) :
    ((g:ℝ) + 1)^a ≤ 2 * (g:ℝ)^a := by
  have ht : (2:ℝ) * a ≤ g := by exact_mod_cast ha
  have hg : 0 ≤ (g:ℝ) := Nat.cast_nonneg _
  have hp : 0 < (g:ℝ)+1 := by positivity
  have hu : (-2:ℝ) ≤ -(1 / ((g:ℝ)+1)) := by
    have h : 1 / ((g:ℝ)+1) ≤ 1 := (div_le_one hp).mpr (by linarith only [hg])
    linarith only [h]
  have hv : (1:ℝ)/2 ≤ 1 + a * (-(1 / ((g:ℝ)+1))) := by
    rw [mul_neg,← mul_div_assoc,mul_one]
    have hz : (a:ℝ) / ((g:ℝ)+1) ≤ 1/2 :=
      (div_le_div_iff₀ hp (by norm_num)).mpr (by linarith only [ht])
    linarith only [hz]
  have hx := hv.trans (one_add_mul_le_pow hu a)
  rw [show 1 + -(1 / ((g:ℝ)+1)) = (g:ℝ) / ((g:ℝ)+1) by
      field_simp; ring,div_pow,div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm] at hx
  exact hx

theorem power_floor (ha : 0 < a) (hm : 2*a ≤ m) (hn : (m:ℝ)^a ≤ N) :
    ∃ g : ℕ, m ≤ g ∧ (g:ℝ)^a ≤ N ∧ N ≤ 2*(g:ℝ)^a := by
  have hm₀ : 0 < m := by omega
  have hn₁ : 1 ≤ N := (one_le_pow₀ (show (1:ℝ) ≤ m by exact_mod_cast hm₀)).trans hn
  have hex : ∃ b : ℕ, N < (b:ℝ)^a := by
    obtain ⟨b,hb⟩ := exists_nat_gt N
    refine ⟨b,hb.trans_le ?_⟩
    simpa only [pow_one] using
      (pow_le_pow_right₀ (hn₁.trans hb.le) (show 1 ≤ a from ha))
  let b := Nat.find hex
  have hb : N < (b:ℝ)^a := Nat.find_spec hex
  have hmb : m < b := by
    by_contra! hl
    exact hb.not_ge ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hl) a).trans hn)
  have hl : ((↑(b-1):ℝ))^a ≤ N :=
    le_of_not_gt (Nat.find_min hex (show b-1 < b by omega))
  refine ⟨b-1,by omega,hl,hb.le.trans ?_⟩
  have hh := step_le_two (show 2*a ≤ b-1 by omega)
  rwa [← Nat.cast_succ,show (b-1).succ = b by omega] at hh

end LogRank.PaneScale
