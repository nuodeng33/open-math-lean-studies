module

public import PairC.Arc

/-! PAIR-CHARTS. The moving coordinates agree with the actual six square rows at every admitted parameter. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

namespace Arc
open Turn

variable (y : Data) {t : ℝ}

lemma first_scaled (ht : t ≠ 0) : M₁ y t/t = y.2.1 1 + param y t*(t*U₁ y t) := by
  rw [M₁,M,param,P,U₁]
  field_simp

lemma next_scaled (ht : t ≠ 0) : M₂ y t/t = y.2.1 2 + param y t*(t*U₂ y t) := by
  rw [M₂,M,param,P,U₂]
  field_simp

lemma last_match (ht : t ≠ 0) (hd : Δ y t ≠ 0) (hq : Q y t ≠ 0) :
    q (moveBase y t) (root y t) 5 =
    trial (moveBase y t) (moveAux y t) (moveSix y t) (param y t) 5 := by
  have he := final_row (p := P y t) (q := Q y t) (k := k y) (r := r y)
    (M₁ := M₁ y t) (M₂ := M₂ y t) (C₁ := C₁ y t) (C₂ := C₂ y t)
    (J₁ := J₁ y t) (J₂ := J₂ y t) (j y) (L₃ y) (y.1 0) (R y t) ht hq
    (slope (m y) (k y) t)
    (compensation _ _ _ _ hd) (compensation _ _ _ _ hd)
  rw [first_scaled y ht,next_scaled y ht,← move_rho] at he
  exact he

set_option maxHeartbeats 400000 in
theorem exact_arc (ht : t ≠ 0) (hd : Δ y t ≠ 0) (hq : Q y t ≠ 0) :
    q (moveBase y t) (root y t) =
    trial (moveBase y t) (moveAux y t) (moveSix y t) (param y t) := by
  ext i
  fin_cases i
  · exact first (j y) (y.2.2 0) ht
  · exact second (m y) (k y) (j y) (y.1 5) (y.2.1 1) (y.2.2 1) (L₁ y) ht
  · exact second (m y) (k y) (j y) (y.1 6) (y.2.1 2) (y.2.2 2) (L₂ y) ht
  · have h := fourth (y.1 5) (y.2.1 1) (y.2.2 1) (L₁ y) 0 ht hd
    rw [mul_zero,add_zero,mul_zero] at h
    exact h
  · have h := fourth (y.1 6) (y.2.1 2) (y.2.2 2) (L₂ y) (R y t) ht hd
    rw [← move_rho] at h
    exact h
  exact last_match y ht hd hq

end Arc

end
end MultiplicationBudget.PairC
