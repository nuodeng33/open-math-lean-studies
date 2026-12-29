import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! Reduction for (x+y)z^5+x^5 y-16 x y^5. The first two rows are
partial derivatives. The remaining relation comes from four parameter derivatives. -/
noncomputable section
namespace FourEnds

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def derivative (b c : ℚ) (v : ℕ → ℕ → V) : Prop :=
  ∀ i j : ℕ, i+j ≤ 19 →
    (7-2*(i:ℚ)) • (v i j + c • v i (j+5)) -
      (2*(i:ℚ)) • v (i-1) (j+1) + (b * (35-2*(i:ℚ))) • v (i+4) (j+1) = 0

structure Rows (v : ℕ → ℕ → V) : Prop where
  dx : derivative 1 (-16) v
  dy : derivative (-16) 1 (fun i j => v j i)
  test : ∀ i j : ℕ, i+j ≤ 8 →
    v (i+12) (j+4) - (16:ℚ) • v (i+10) (j+6) + (96:ℚ) • v (i+8) (j+8)
     - (256:ℚ) • v (i+6) (j+10) + (256:ℚ) • v (i+4) (j+12) = 0

variable {v : ℕ → ℕ → V}

def scale (i j : ℕ) : ℚ := 56 * (19 - i - j : ℚ)

theorem scale_pos (i j : ℕ) (h : i+j ≤ 18) : scale i j ≠ 0 := by
  have hc : (i:ℚ) + (j:ℚ) < 19 := by exact_mod_cast (show i+j<19 by omega)
  unfold scale
  rw [sub_sub]
  exact mul_ne_zero (by decide) (sub_ne_zero.mpr (ne_of_gt hc))

theorem left (h : Rows v) (i j : ℕ) (he : i+j ≤ 18) :
    scale i j • v (i+5) (j+1) =
      (-(33-2*(j:ℚ)) * (5-2*i) - (5-2*i)*(2+2*j)) • v (i+1) j +
      ((33-2*(j:ℚ)) * (2+2*i) + (5-2*i)*(5-2*j)) • v i (j+1) := by
  have hx := h.dx (i+1) j (by omega)
  have hy := h.dy (j+1) i (by omega)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.add_assoc] at hx hy
  unfold scale
  linear_combination (norm := module) (33-2*(j:ℚ)) • hx - (5-2*(i:ℚ)) • hy

theorem right (h : Rows v) (i j : ℕ) (he : i+j ≤ 18) :
    ((16:ℚ) * scale i j) • v (i+1) (j+5) =
      (-(5-2*(j:ℚ)) * (5-2*i) - (33-2*i)*(2+2*j)) • v (i+1) j +
      ((5-2*(j:ℚ)) * (2+2*i) + (33-2*i)*(5-2*j)) • v i (j+1) := by
  have hx := h.dx (i+1) j (by omega)
  have hy := h.dy (j+1) i (by omega)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.add_assoc] at hx hy
  unfold scale
  linear_combination (norm := module) (5-2*(j:ℚ)) • hx - (33-2*(i:ℚ)) • hy

end FourEnds
end