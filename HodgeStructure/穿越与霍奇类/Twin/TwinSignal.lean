import TwinRisk

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {I : Type*} {G : Type*} [AddCommGroup G] (c : DoubleCover G)

variable [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]

def calibration (I : Type*) [Fintype I] [DecidableEq I] (c : DoubleCover G) : ℝ :=
  (↑(∑ y, delta (origin I c) y * traceTable I c y) : ℝ)

def reading (f : (Positions I c → Bool) → ℝ) : ℝ :=
  ∑ w, (delta (origin I c) w : ℝ) * weighted c f w

theorem calibration_pos : 0 < calibration I c := by
  unfold calibration
  exact_mod_cast peak (I := I) c

theorem signal (f : (Positions I c → Bool) → ℝ) :
    reading c f = calibration I c * contrast f := by
  unfold reading calibration
  rw [Int.cast_sum,Finset.sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [factor_weight,Int.cast_mul]
  ring

theorem kernel_iff (f : (Positions I c → Bool) → ℝ) :
    reading c f = 0 ↔ faceSum f := by
  rw [signal,face_iff,mul_eq_zero,or_iff_right (calibration_pos c).ne']

theorem minimum_error (f : (Positions I c → Bool) → ℝ) (r : ℝ) :
    (∃ g, faceSum g ∧ ∀ z, |f z - g z| ≤ r) ↔
      |reading c f| ≤ calibration I c * (2 ^ (Fintype.card I * Fintype.card G) * r) := by
  rw [risk f,signal,abs_mul,abs_of_pos (calibration_pos c),
    mul_le_mul_iff_right₀ (calibration_pos c), Fintype.card_fun,Fintype.card_bool,size]
  simp

instance [Nonempty I] : Nonempty (Positions I c) :=
  ⟨(origin I c).symm (Classical.arbitrary I,0)⟩

theorem strict_read [Nonempty I] {f : (Positions I c → Bool) → ℝ}
    (h : ∀ z, |bitTarget z - f z| < 1/2) : 0 < reading c f := by
  rw [signal]
  exact mul_pos (calibration_pos c) (strict_signal h)

theorem full_bit [Nonempty I] : 0 < reading c (bitTarget (I := Positions I c)) :=
  strict_read c (by intro z; simp)

end
end RulingTrace
