import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ConeAction

def wedge (f g : ℝ × ℝ) : ℝ := f.1 * g.2 - f.2 * g.1

def defect (χ χ' ω w : ℝ) := ω - (χ * ω + χ' * w)

theorem reeb_plane (r a b s : ℝ) (hs : 0 < s) :
    wedge (r * a, -(r * b) / s) (r * b, r * a * s) =
      r ^ 2 * (s * a ^ 2 + b ^ 2 / s) := by
  simp only [wedge]
  field_simp
  ring

theorem adapted (r a b s : ℝ) (hs : 0 < s) :
    0 ≤ wedge (r * a, -(r * b) / s) (r * b, r * a * s) := by
  rw [reeb_plane r a b s hs]
  positivity

theorem comparison {χ χ' w ω : ℝ} (hw : 0 ≤ w) (hd : χ' ≤ 0) :
    (1 - χ) * ω ≤ defect χ χ' ω w := by
  unfold defect
  linarith [mul_nonpos_of_nonpos_of_nonneg hd hw]

theorem semipos {χ χ' w ω : ℝ} (hw : 0 ≤ w) (hd : χ' ≤ 0)
    (hχ : χ ≤ 1) (hω : 0 ≤ ω) : 0 ≤ defect χ χ' ω w :=
  le_trans (mul_nonneg (sub_nonneg.mpr hχ) hω) (comparison hw hd)

theorem strict_exit {χ χ' w ω : ℝ} (hw : 0 ≤ w) (hd : χ' ≤ 0)
    (hχ : χ < 1) (hω : 0 < ω) : 0 < defect χ χ' ω w :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr hχ) hω) (comparison hw hd)

end ConeAction
