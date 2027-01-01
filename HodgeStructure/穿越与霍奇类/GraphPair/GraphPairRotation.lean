import GraphPairKernel

namespace GraphPair

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def turn : Module.End ℚ (V × V) where
  toFun p := (-p.2,p.1)
  map_add' := by intros; simp [add_comm]
  map_smul' := by intros; simp

theorem turn_eq (p : V × V) : turn p = (-p.2,p.1) := rfl

theorem turn_skew (q : Form V) : Skew (both q) turn := by
  intro v w
  rw [turn_eq,turn_eq,both_eq,both_eq,map_neg,map_neg,LinearMap.neg_apply]
  ring

theorem turn_square : Square (turn (V := V)) 1 := by
  intro v
  ext <;> simp [turn_eq]

end GraphPair
