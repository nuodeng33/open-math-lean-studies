import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace MF25.ARadicalFlux

/-- Subtraction recovers the second component without dividing by k. -/
theorem adjacent_pivot (k A B : ℝ) :
    ∃! p : ℝ × ℝ, p.1 + k*p.2 = A ∧ p.1 + (k+1)*p.2 = B := by
  refine ⟨(A-k*(B-A), B-A), ?_, ?_⟩
  · constructor <;> dsimp <;> ring
  · rintro ⟨x,y⟩ ⟨ha,hb⟩
    dsimp at ha hb
    apply Prod.ext
    · change x = A-k*(B-A)
      linear_combination (k+1)*ha - k*hb
    · change y = B-A
      linear_combination hb - ha

/-- Each extreme forces both endpoint signs and saturation of the count. -/
theorem flux_bounds {e r n h F : ℤ} (he : e = -1 ∨ e = 1) (hr : r = -1 ∨ r = 1)
    (hn : 0 ≤ n ∧ n ≤ 9) (hh : -n ≤ h ∧ h ≤ n)
    (_hs : n = 9 → r = -e) (hf : F = -e+r-2*h) :
    (-20 ≤ F ∧ F ≤ 20) ∧
    (F = 20 → e = -1 ∧ r = 1 ∧ n = 9 ∧ h = -9) ∧
    (F = -20 → e = 1 ∧ r = -1 ∧ n = 9 ∧ h = 9) := by
  omega

/-- With e = 1 and r = -1, the two counts give complementary residues mod 4. -/
theorem even_flux {F : ℤ} (hl : -20 ≤ F) (hu : F ≤ 16) (he : Even F) :
    ∃ n j : ℤ, (n = 8 ∨ n = 9) ∧ 0 ≤ j ∧ j ≤ n ∧ F = -2-2*(2*j-n) := by
  obtain ⟨k, hk⟩ := he
  by_cases h : F % 4 = 0
  · exact ⟨9, (16-F)/4, by omega⟩
  · exact ⟨8, (14-F)/4, by omega⟩

#print axioms adjacent_pivot
#print axioms flux_bounds
#print axioms even_flux

end MF25.ARadicalFlux
