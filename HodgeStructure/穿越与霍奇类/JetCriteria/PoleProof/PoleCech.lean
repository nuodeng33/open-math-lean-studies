import Mathlib.Tactic.NoncommRing

/-! Identities before reduction modulo the square-zero ideal. -/
namespace PoleCech
variable {R : Type*} [Ring R]

def defect (a b c : R) := a*b-c
def comm (x y a : R) := x*a-a*y

theorem tetra (a b c d e f : R) :
    a * defect b c e - defect d c f + defect a e f - defect a b d * c = 0 := by
  unfold defect
  noncomm_ring

theorem face (x y z a b c : R) :
    a * comm y z b - comm x z c + comm x y a * b =
      comm x z (defect a b c) := by
  unfold defect comm
  noncomm_ring

theorem vertical (x y a : R) (hx : x*x = 0) (hy : y*y = 0) :
    x * comm x y a + comm x y a * y = 0 := by
  calc
    _ = x*x*a - a*(y*y) := by unfold comm; noncomm_ring
    _ = 0 := by rw [hx,hy,zero_mul,mul_zero,sub_self]

theorem change (x y a h : R) (hx : x*x = 0) (hy : y*y = 0) :
    comm x y (a + x*h + h*y) = comm x y a := by
  calc
    _ = comm x y a + x*x*h - h*(y*y) := by unfold comm; noncomm_ring
    _ = _ := by rw [hx,hy,zero_mul,mul_zero,add_zero,sub_zero]

theorem data (x y z a b c d e f h : R) (hx : x*x = 0) (hy : y*y = 0) :
    (a * defect b c e - defect d c f + defect a e f - defect a b d * c = 0) ∧
    (a * comm y z b - comm x z c + comm x y a * b =
      comm x z (defect a b c)) ∧
    x * comm x y a + comm x y a * y = 0 ∧
    comm x y (a + x*h + h*y) = comm x y a :=
  ⟨tetra _ _ _ _ _ _,face _ _ _ _ _ _,vertical _ _ _ hx hy,change _ _ _ _ hx hy⟩

end PoleCech
