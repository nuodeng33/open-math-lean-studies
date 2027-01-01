import ResidueFrameSpecialize

namespace ResidueFrame

variable {k : ℕ} {R : Type*} [Ring R]

abbrev Square (k : ℕ) (R : Type*) := Matrix (Fin k) (Fin k) R

def block (c : Fin k → R) : Square k R :=
  Matrix.of fun i j => (if i=j then c i else 0)+(if j.val+1=i.val then 1 else 0)

theorem block_entry (c : Fin k → R) (i j : Fin k) :
    block c i j=(if i=j then c i else 0)+(if j.val+1=i.val then 1 else 0) := rfl

theorem block_diag (c : Fin k → R) (i : Fin k) : block c i i=c i := by
  simp [block_entry]

theorem block_left (c : Fin k → R) (A : Square k R) (i j : Fin k) :
    (block c * A) i j=c i*A i j +
    ∑ l : Fin k, if l.val+1=i.val then A l j else 0 := by
  simp only [Matrix.mul_apply,block_entry,add_mul,ite_mul,one_mul,zero_mul,
    Finset.sum_add_distrib]
  simp

theorem block_right (c : Fin k → R) (A : Square k R) (i j : Fin k) :
    (A * block c) i j=A i j*c j +
    ∑ l : Fin k, if j.val+1=l.val then A i l else 0 := by
  simp only [Matrix.mul_apply,block_entry,mul_add,mul_ite,mul_one,mul_zero,
    Finset.sum_add_distrib]
  simp

theorem lower_zero (c : Fin k → R) (n : ℕ) (i j : Fin k) (h : i.val<j.val) :
    (block c ^ n) i j=0 := by
  induction n generalizing i with
  | zero => simp [show i≠j from fun h' => by subst j; omega]
  | succ n ih =>
    rw [pow_succ',block_left,ih _ h,mul_zero,zero_add]
    apply Finset.sum_eq_zero
    intro l _
    split
    · exact ih l (by omega)
    · rfl

theorem high_zero (c : Fin k → R) (n : ℕ) (i j : Fin k) (h : j.val+n<i.val) :
    (block c ^ n) i j=0 := by
  induction n generalizing i with
  | zero => simp [show i≠j from fun h' => by subst j; omega]
  | succ n ih =>
    rw [pow_succ',block_left,ih _ (by omega),mul_zero,zero_add]
    apply Finset.sum_eq_zero
    intro l _
    split
    · exact ih l (by omega)
    · rfl

theorem diag_pow (c : Fin k → R) (n : ℕ) (i : Fin k) :
    (block c ^ n) i i=c i^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',block_left,ih,pow_succ' (c i)]
    suffices (∑ l : Fin k, if l.val+1=i.val then (block c ^ n) l i else 0)=0 by
      rw [this,add_zero]
    apply Finset.sum_eq_zero
    intro l _
    split
    · exact lower_zero c n l i (by omega)
    · rfl

end ResidueFrame
