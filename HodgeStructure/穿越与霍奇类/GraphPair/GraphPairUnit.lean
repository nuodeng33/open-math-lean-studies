import GraphPairGram

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def slide (A : Module.End ℚ V) (r : ℚ) := A + r • LinearMap.id

theorem slide_eq (A : Module.End ℚ V) (r : ℚ) (x : V) : slide A r x = A x + r • x := rfl

theorem slide_sim {q : Form V} {A : Module.End ℚ V} {a : ℚ} (ha : Skew q A)
    (hs : Square A a) (r : ℚ) : Sim q (slide A r) (a+r^2) := by
  intro x y
  have h : q (A x) (A y) = a*q x y := by
    rw [ha,hs,map_smul,smul_eq_mul]
    ring
  simp only [slide_eq,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [h,ha]
  ring

theorem slide_diff (A : Module.End ℚ V) (r : ℚ) (x : V) :
    slide A r x - slide A (-r) x = (2*r) • x := by
  rw [slide_eq,slide_eq]
  module

end GraphPair
