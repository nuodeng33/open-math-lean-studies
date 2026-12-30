import HaloDual
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
namespace Mirror

@[simp] theorem first_mul (x y : Mirror k A) : piA (x*y) = piA x * piA y := rfl
@[simp] theorem next_mul (x y : Mirror k A) (t : A) :
    piD (x*y) t = piD y (piA x*t) + piD x (piA y*t) := rfl
@[simp] theorem first_one : piA (1:Mirror k A) = 1 := rfl
@[simp] theorem next_one : piD (1:Mirror k A) = 0 := rfl

instance : CommRing (Mirror k A) where
  mul_comm x y := by
    apply mirror_ext
    · simp [mul_comm]
    · intro; simp [add_comm]
  mul_assoc x y z := by
    apply mirror_ext
    · simp [mul_assoc]
    · intro t
      simp only [next_mul,first_mul,mul_assoc]
      rw [mul_left_comm (piA z) (piA x),mul_left_comm (piA y) (piA x)]
      abel
  one_mul x := by apply mirror_ext <;> simp
  mul_one x := by apply mirror_ext <;> simp
  zero_mul x := by apply mirror_ext <;> simp
  mul_zero x := by apply mirror_ext <;> simp
  left_distrib x y z := by apply mirror_ext <;> simp [mul_add,add_mul,add_add_add_comm]
  right_distrib x y z := by apply mirror_ext <;> simp [add_mul,add_add_add_comm]


end Mirror
end
end Sections
