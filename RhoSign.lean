module

public import RhoData

@[expose] public section

/-! A rational interval proof of the sign of the actual checked mark
polynomial at the positive root ρ^11=11!. -/
open scoped BigOperators

namespace IE28.Rho.Data

def rootLo : ℚ := 49092387795843953590346026 / 10000000000000000000000000
def rootHi : ℚ := 49092387795843953590346027 / 10000000000000000000000000

def markUpper : ℚ := ∑ i : Fin 11, T i * (if 0 ≤ T i then rootHi else rootLo)^i.val
def markLower : ℚ := ∑ i : Fin 11, T i * (if 0 ≤ T i then rootLo else rootHi)^i.val

theorem bracketLo : rootLo^11 < (Nat.factorial 11 : ℚ) := by decide +kernel
theorem bracketHi : (Nat.factorial 11 : ℚ) < rootHi^11 := by decide +kernel
theorem lowerIntegerBound : (-(17:ℚ)/(10:ℚ)^11)*(Nat.factorial 11 : ℚ) < markLower := by decide +kernel
theorem upperIntegerBound : markUpper < (-(16:ℚ)/(10:ℚ)^11)*(Nat.factorial 11 : ℚ) := by decide +kernel

theorem root_bounded (ρ : ℝ) (hρ : 0 < ρ) (h : ρ^11 = (Nat.factorial 11 : ℝ)) :
    (rootLo : ℝ) ≤ ρ ∧ ρ ≤ (rootHi : ℝ) := by
  have hL : (rootLo : ℝ)^11 < ρ^11 := by rw [h]; exact_mod_cast bracketLo
  have hH : ρ^11 < (rootHi : ℝ)^11 := by rw [h]; exact_mod_cast bracketHi
  have hh : (0 : ℝ) ≤ (rootHi : ℝ) := by norm_num [rootHi]
  exact ⟨(lt_of_pow_lt_pow_left₀ 11 hρ.le hL).le,(lt_of_pow_lt_pow_left₀ 11 hh hH).le⟩

theorem checked_mark_interval (ρ : ℝ) (hρ : 0 < ρ) (h : ρ^11 = (Nat.factorial 11 : ℝ)) :
    -(17:ℝ)/(10:ℝ)^11 < eval ρ T/(Nat.factorial 11 : ℝ) ∧
     eval ρ T/(Nat.factorial 11 : ℝ) < -(16:ℝ)/(10:ℝ)^11 := by
  obtain ⟨hL,hH⟩ := root_bounded ρ hρ h
  have hLo : (0 : ℝ) ≤ (rootLo : ℝ) := by norm_num [rootLo]
  have hML : (markLower : ℝ) ≤ eval ρ T := by
    simp only [markLower,eval,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLo hL _) (by exact_mod_cast hi)
    · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hρ.le hH _) (by exact_mod_cast le_of_not_ge hi)
  have hMH : eval ρ T ≤ (markUpper : ℝ) := by
    simp only [markUpper,eval,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hH _) (by exact_mod_cast hi)
    · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hLo hL _) (by exact_mod_cast le_of_not_ge hi)
  have hP : (0 : ℝ) < (Nat.factorial 11 : ℝ) := by positivity
  constructor
  · refine (lt_div_iff₀ hP).2 (lt_of_lt_of_le ?_ hML)
    exact_mod_cast lowerIntegerBound
  · refine (div_lt_iff₀ hP).2 (lt_of_le_of_lt hMH ?_)
    exact_mod_cast upperIntegerBound

#print axioms IE28.Rho.Data.checked_mark_interval

end IE28.Rho.Data
