import HbClasses

namespace HiggsBlocks
variable {W Y Z : Type}
variable [AddCommGroup W] [Module ℚ W] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup Z] [Module ℚ Z]
variable {N : Module.End ℚ W} {E : W →ₗ[ℚ] Y} {D : Y →ₗ[ℚ] W}

def undo (N : Module.End ℚ W) : ℕ → Module.End ℚ W
  | 0 => 0
  | n+1 => (-1/2 : ℚ) • (1 + (undo N n).comp N)

theorem undo_step (N : Module.End ℚ W) (v : W) (n : ℕ) :
    undo N (n+1) v = (-1/2:ℚ) • (v + undo N n (N v)) := rfl

theorem backstep (h : Link N E D) (v : W) : N (D (E v)) = D (E (N v)) := by
  rw [h,h,map_sub,map_smul]

theorem undo_left (h : Link N E D) (v : W) (n : ℕ) (z : (N^n) v = 0) :
    undo N n (D (E v)) = v := by
  induction n generalizing v with
  | zero => simp only [pow_zero,one_apply_eq_self] at z; simp [undo,z]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at z
    rw [undo_step,backstep h,ih _ z,h]
    module

theorem undo_right (h : Link N E D) (v : W) (n : ℕ) (z : (N^n) v = 0) :
    D (E (undo N n v)) = v := by
  induction n generalizing v with
  | zero => simp only [pow_zero,one_apply_eq_self] at z; simp [undo,z]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at z
    rw [undo_step,map_smul,map_smul,map_add,map_add,ih _ z,h]
    module

end HiggsBlocks
