import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! A characteristic-zero certificate for the degree twelve quotient of
(x+y) z^5 + x^5 y + x y^5. No finite-field rank or black-box certificate is assumed. -/
noncomputable section
namespace DoublePlane

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def reflect (v : ℕ → ℕ → V) := fun i j => v j i

def Relation (v : ℕ → ℕ → V) :=
  ∀ i j : ℕ, i+j ≤ 7 →
    (3-2*(i:ℚ)) • (v i j + v i (j+5)) -
      (2*(i:ℚ)) • v (i-1) (j+1) + (15-2*(i:ℚ)) • v (i+4) (j+1) = 0

structure Vanish (v : ℕ → ℕ → V) : Prop where
  interior : ∀ i j : ℕ, 2 ≤ i → 2 ≤ j → i+j ≤ 12 → v i j = 0
  dx : Relation v
  dy : Relation (reflect v)

variable {v : ℕ → ℕ → V}

theorem turn (h : Vanish v) : Vanish (reflect v) :=
  ⟨fun i j hi hj hk => h.interior j i hj hi (by omega),h.dy,h.dx⟩

theorem low (h : Vanish v) : v 2 1 = 0 := by
  have hy := h.dy 2 1 (by decide)
  have hx := h.dx 2 1 (by decide)
  norm_num [reflect, h.interior 2 6 (by decide) (by decide) (by decide),
    h.interior 6 2 (by decide) (by decide) (by decide)] at hx hy
  linear_combination (norm := module) ((1/15:ℚ) • hx) - ((4/15:ℚ) • hy)

theorem mid (h : Vanish v) (i : ℕ) (ha : 2 ≤ i) (hb : i ≤ 6) : v i 1 = 0 := by
  by_cases hc : i = 2
  · exact hc.symm ▸ low h
  have hy := h.dy 2 (i-1) (by omega)
  simp only [reflect, show i - 1 + 1 = i by omega, show i - 1 + 5 = i+4 by omega,
    h.interior (i-1) 2 (by omega) (by omega) (by omega),
    h.interior (i+4) 2 (by omega) (by omega) (by omega),
    h.interior i 6 (by omega) (by omega) (by omega)] at hy
  linear_combination (norm := module) (-1/4:ℚ) • hy

theorem two (h : Vanish v) : v 2 0 = 0 ∧ v 1 1 = 0 := by
  have hx := h.dx 2 0 (by decide)
  have hy := h.dy 1 1 (by decide)
  norm_num [reflect,mid h 6 (by decide) (by decide),
    h.interior 2 5 (by decide) (by decide) (by decide)] at hx hy
  constructor
  · linear_combination (norm := module) (-1/9:ℚ) • hx - (4/9:ℚ) • hy
  · linear_combination (norm := module) (-2/9:ℚ) • hx + (1/9:ℚ) • hy

theorem edge (h : Vanish v) (i : ℕ) (ha : 3 ≤ i) (hb : i ≤ 7) :
    v i 0 = 0 ∧ v (i+4) 1 = 0 := by
  have hx := h.dx i 0 (by omega)
  have hy := h.dy 1 (i-1) (by omega)
  simp only [reflect, show i - 1 + 1 = i by omega, show i - 1 + 5 = i+4 by omega,
    show 1 - 1 = (0:ℕ) by decide, show 0+1=(1:ℕ) by decide,
    mid h (i-1) (by omega) (by omega),
    h.interior i 5 (by omega) (by omega) (by omega)] at hx hy
  have hz : (33-6*(i:ℚ)) • v i 0 = 0 := by
    linear_combination (norm := module) hx - (15-2*(i:ℚ)) • hy
  have hn : (33-6*(i:ℚ)) ≠ 0 := by interval_cases i <;> norm_num
  have hv : v i 0 = 0 := by
    simpa [hn] using congrArg (fun a : V => (33-6*(i:ℚ))⁻¹ • a) hz
  refine ⟨hv,?_⟩
  linear_combination (norm := module) hy + (2:ℚ) • hv

end DoublePlane
end