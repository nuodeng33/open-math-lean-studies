import ContactProduct

namespace TwinContact
variable {R : Type*} [CommRing R] {t : R} {q : ℕ}

theorem thin (x h : R) (ht : t*t=0) (k : ℕ) (i j : Fin (2*q-1))
    (hi : i.val < j.val+k) : t • ((arrow x h t q ^ k) i j) = 0 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero,Matrix.one_apply_ne (show i≠j by intro e;subst i;omega),smul_zero]
  | succ k ih =>
    rw [pow_succ]
    nth_rw 2 [arrow]
    rw [mul_add,mul_smul_comm,Matrix.add_apply,Matrix.smul_apply,smul_add,
        smul_smul,ht,zero_smul,add_zero,down_right]
    split
    · rename_i hw
      rw [← smul_mul_assoc,ih ⟨_,hw⟩ (by simp only;omega),zero_mul]
    · rw [smul_zero]

theorem gate (x h : R) (ht : t*t=0) (k : ℕ) (i j : Fin (2*q-1))
    (hi : i.val+1 < j.val+k) : (arrow x h t q ^ k) i j = 0 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero,Matrix.one_apply_ne (show i≠j by intro e;subst i;omega)]
  | succ k ih =>
    rw [pow_succ]
    nth_rw 2 [arrow]
    rw [mul_add,mul_smul_comm,Matrix.add_apply,Matrix.smul_apply,mul_slot,
        ← smul_mul_assoc,thin x h ht k i j (by omega),zero_mul,add_zero,down_right]
    split
    · rename_i hw
      rw [ih ⟨_,hw⟩ (by simp only;omega),zero_mul]
    · rfl

theorem dies (x h : R) (ht : t*t=0) (q : ℕ) :
    arrow x h t q ^ (2*q) = 0 := by
  apply Matrix.ext
  intro i j
  exact gate x h ht _ i j (by omega)

end TwinContact
