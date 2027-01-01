import SixObstruction
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

namespace SixStep
variable {R : Type*} [CommRing R] {n i j : ℕ}
abbrev Block (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) R
def Low (A : Block R n) (i : ℕ) : Prop :=
  ∀ r s : Fin n, s.val < r.val+i → A r s=0

variable {A B D H : Block R n}
theorem low_mul (ha : Low A i) (hb : Low B j) : Low (A*B) (i+j) := by
  intro r s h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero ?_
  intro k _
  by_cases u : k.val<r.val+i
  · rw [ha r k u,zero_mul]
  · rw [hb k s (by omega),mul_zero]

theorem low_pow (ha : Low A 1) (i : ℕ) : Low (A^i) i := by
  induction i with
  | zero =>
    intro r s h
    rw [pow_zero,Matrix.one_apply_ne (by intro e;subst r;omega)]
  | succ i ih =>
    rw [pow_succ]
    exact low_mul ih ha

theorem low_add (ha : Low A i) (hb : Low B i) : Low (A+B) i := by
  intro r s h
  rw [Matrix.add_apply,ha r s h,hb r s h,zero_add]

theorem low_diff (ha : Low A 1) (hd : Low (D*A-A*D) 1) (i : ℕ) :
    Low (D*A^i-A^i*D) i := by
  induction i with
  | zero => intro r s _; simp
  | succ i ih =>
    rw [pow_succ,show D*(A^i*A)-A^i*A*D =
         (D*A^i-A^i*D)*A+A^i*(D*A-A*D) by noncomm_ring]
    exact low_add (low_mul ih ha) (low_mul (low_pow ha _) hd)

def near (H : Block R n) (i : ℕ) : Prop :=
  ∀ r s : Fin n, s.val+i ≤ r.val → H r s=0

theorem near_trace (hp : near H i) (ha : Low A i) : Matrix.trace (A*H)=0 := by
  unfold Matrix.trace
  refine Finset.sum_eq_zero ?_
  intro r _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine Finset.sum_eq_zero ?_
  intro s _
  by_cases h : s.val<r.val+i
  · rw [ha r s h,zero_mul]
  · rw [hp s r (by omega),mul_zero]

theorem lower (ha : Low A 1) (hd : Low (D*A-A*D) 1)
    (hp : near H i) (hg : H*A^i - A^i*H = A^i) :
    Matrix.trace (A^i*D)=0 := by
  have u := near_trace hp (low_diff ha hd i)
  rw [sub_mul,Matrix.trace_sub,mul_assoc,Matrix.trace_mul_comm D,
    Matrix.trace_mul_comm (A^i*D)] at u
  rw [←hg,sub_mul,Matrix.trace_sub,mul_assoc H,←neg_eq_zero,neg_sub]
  exact u

end SixStep
