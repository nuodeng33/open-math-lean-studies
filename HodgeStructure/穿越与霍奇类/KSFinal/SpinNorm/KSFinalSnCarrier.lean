import KSFinalSnTrace

namespace KSFinal
namespace SpinNorm

/-- Two rational hyperbolic planes and four negative squares. -/
def target (v : V) : ℚ :=
  (v 0)^2 - (v 1)^2 + (v 2)^2 - (v 3)^2 -
    (v 4)^2 - (v 5)^2 - (v 6)^2 - (v 7)^2

def right (v : V) : V :=
  ![v 4, v 0, (15*v 1 - 13*v 2)/2, (13*v 1 - 15*v 2)/2,
    2*v 3 + 7*v 5 + v 6 + 14*v 7, -2*v 3 + 7*v 5 - v 6 - 14*v 7,
    -4*v 3 - 2*v 6 + 14*v 7, 2*v 3 - 6*v 6]

def rightInv (v : V) : V :=
  ![v 1, (15*v 2 - 13*v 3)/28, (13*v 2 - 15*v 3)/28,
    (v 4 - v 5 - 2*v 6 + v 7)/14, v 0, (v 4 + v 5)/14,
    (v 4 - v 5 - 2*v 6 - 6*v 7)/42, (v 4 - v 5 + v 6)/42]

theorem right_right (v : V) : right (rightInv v) = v := by
  funext i
  fin_cases i <;> simp [right, rightInv] <;> ring

theorem right_left (v : V) : rightInv (right v) = v := by
  funext i
  fin_cases i <;> simp [right, rightInv] <;> ring

theorem target_diagonal (v : V) : target (right v) = diagForm v := by
  simp [target, right, diagForm]
  ring

/-- A specified rational isometry. -/
def carrier : V ≃ₗ[ℚ] V where
  toFun v := right (leftInv v)
  invFun v := left (rightInv v)
  left_inv v := by exact (congrArg left (right_left (leftInv v))).trans (left_right v)
  right_inv v := by exact (congrArg right (left_left (rightInv v))).trans (right_right v)
  map_add' x y := by
    funext i
    fin_cases i <;> simp [right, leftInv] <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [right, leftInv] <;> ring

theorem carrier_iso (v : V) : target (carrier v) = traceForm v := by
  change target (right (leftInv v)) = _
  rw [target_diagonal, ← trace_diagonal, left_right]

end SpinNorm
end KSFinal
