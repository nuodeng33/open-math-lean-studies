import PlaneAction
import Mathlib.Algebra.Algebra.Equiv

noncomputable section
namespace Plane

variable {K T H : Type*} [Field K] [AddCommGroup T] [Module K T]
  [Ring H] [Algebra K H] {A : Table K T H}


variable (m : Mirror A)

theorem fixes_unit : flip m 1 = 1 := (fixed m _).2 (kill_one m.u)

theorem trace_eq (x : H) : A.tr (flip m x) = A.tr x := by
  rw [flip_eq, map_sub, map_smul, m.u.zero, smul_zero, sub_zero]

theorem scalar_eq (x : H) : A.eps (flip m x) = A.eps x := by
  simp [flip_eq,m.u.aug]

theorem flip_product (x y : H) : flip m (x * y) = flip m x * flip m y := by
  rw [flip_eq m (x*y),read_product, map_add, map_smul, map_smul,
      flip_eq m x, sub_mul, smul_mul_assoc, m.u.right, scalar_eq, read_flip,
      map_neg, neg_smul, flip_eq m y, mul_sub, mul_smul_comm,
      m.u.left]
  simp only [smul_add,smul_neg]
  abel

theorem flip_pair (x y : H) : A.tr (flip m x * flip m y) = A.tr (x*y) := by
  rw [← flip_product, trace_eq]

def automorphism : H ≃ₐ[K] H where
  toFun := flip m
  invFun := flip m
  left_inv := twice m
  right_inv := twice m
  map_mul' := flip_product m
  map_add' := map_add _
  map_smul' := map_smul _

theorem positive_product {x y : H} (h₁ : A.eps x = 0) (h₂ : A.eps y = 0) :
    (automorphism m) (x*y) = x*y := by
  apply (fixed m _).2
  simp [read_product,h₁,h₂]

end Plane
