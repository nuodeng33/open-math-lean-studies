import Mathlib.Algebra.Module.LinearMap.Basic

namespace FibreTrace

variable {M A B : Type*} [AddCommGroup M] [AddCommGroup A] [AddCommGroup B]

theorem doubleZero (a : A →+ M) (b : M →+ A) (u v : M →+ M)
    (ua : ∀ x, u (a x) = a x) (bu : ∀ y, b (u y) = b y)
    (cross : ∀ y, u (v y) = - v (u y)) (x : A) :
    (2 : ℕ) • b (v (a x)) = 0 := by
  have e : b (v (a x)) = -b (v (a x)) := by
    calc
      _ = b (u (v (a x))) := (bu _).symm
      _ = _ := by rw [cross, ua, map_neg]
  rw [two_nsmul]
  conv => lhs; lhs; rw [e]
  exact neg_add_cancel _

theorem unnormalized (a : A →+ M) (b : M →+ A) (c : B →+ M) (d : M →+ B)
    (u v : M →+ M) (l k : ℕ)
    (ba : ∀ x, b (a x) = l • x)
    (cd : ∀ y, c (d y) = (k*2) • (y + v y))
    (ua : ∀ x, u (a x) = a x) (bu : ∀ y, b (u y) = b y)
    (cross : ∀ y, u (v y) = - v (u y)) (x : A) :
    b (c (d (a x))) = ((k*2)*l) • x := by
  rw [cd, map_nsmul, map_add, smul_add, ba, ← mul_smul]
  rw [mul_smul k 2, doubleZero a b u v ua bu cross, smul_zero, add_zero]

theorem twoWays (a : A →+ M) (b : M →+ A) (c : B →+ M) (d : M →+ B)
    (u v : M →+ M) (ba : ∀ x, b (a x) = (8 : ℕ) • x)
    (dc : ∀ x, d (c x) = (8 : ℕ) • x)
    (ab : ∀ y, a (b y) = (4 : ℕ) • (y + u y))
    (cd : ∀ y, c (d y) = (4 : ℕ) • (y + v y))
    (ua : ∀ x, u (a x) = a x) (bu : ∀ y, b (u y) = b y)
    (vc : ∀ x, v (c x) = c x) (dv : ∀ y, d (v y) = d y)
    (cross : ∀ y, u (v y) = - v (u y)) :
    (∀ x, b (c (d (a x))) = (32 : ℕ) • x) ∧
    (∀ y, d (a (b (c y))) = (32 : ℕ) • y) := by
  have rev (y : M) : v (u y) = - u (v y) := by rw [cross,neg_neg]
  exact ⟨unnormalized a b c d u v 8 2 ba cd ua bu cross,
    unnormalized c d a b v u 8 2 dc ab vc dv rev⟩

end FibreTrace