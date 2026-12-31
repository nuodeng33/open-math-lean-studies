import Mathlib.Algebra.Group.Torsion
import Mathlib.Algebra.Group.Hom.Instances

/-! Integral divisions on a short cochain complex. -/
namespace PFBridge

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [IsAddTorsionFree C] {m n : ℕ}

theorem killFixed (d : A →+ B) (δ : B →+ C)
    (sq : ∀ a, δ (d a) = 0)
    (x : B) (c : C) (hm : m ≠ 0) (hn : n ≠ 0)
    (diff : δ x = n • c)
    (u : A) (v : B)
    (bounded : m • x = d u + m • n • v) :
    c = δ v := by
  have h := congrArg δ bounded
  rw [map_nsmul, diff, map_add, sq, zero_add, map_nsmul, map_nsmul] at h
  apply IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
  exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hm (AddCommute.all _ _) h

/-- The lift can be changed modulo the lower modulus and boundaries. -/
theorem compatible (d : A →+ B) (δ : B →+ C)
    (sq : ∀ a, δ (d a) = 0) (hm : m ≠ 0) (hn : n ≠ 0)
    (x y : B) (c : C) (b : A) (f : B)
    (diff : δ x = n • c)
    (lift : y = x + d b + n • f)
    (u : A) (v : B)
    (bounded : m • y = d u + m • n • v) :
    c = δ (v - f) := by
  have s : δ y = n • (c + δ f) := by
    rw [lift, map_add, map_add, diff, sq, add_zero, map_nsmul, nsmul_add]
  have h := killFixed d δ sq y (c + δ f) hm hn s u v bounded
  rw [map_sub, ← h, add_sub_cancel_right]

omit [IsAddTorsionFree C] in
theorem divisibleAgainstTorsion (b : A →+ B →+ C)
    (x : A) (y z : B) (hx : m • x = 0) (hy : y = m • z) :
    b x y = 0 := by
  rw [hy, map_nsmul]
  have h := congrArg (fun t => b t z) hx
  simpa only [map_nsmul, AddMonoidHom.nsmul_apply, map_zero, AddMonoidHom.zero_apply] using h

end PFBridge
