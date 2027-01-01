import HbAlgebra

namespace HiggsBlocks

variable {W Y Z : Type}
variable [AddCommGroup W] [Module ℚ W] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup Z] [Module ℚ Z]

def spill (N : Module.End ℚ W) (v : W) : W × W := (-v - N v, v)
def turn (N : Module.End ℚ W) (ab : W × W) : W × W :=
  (ab.1 + (ab.2-ab.1) + N (ab.2-ab.1), ab.1)

def boundary (N : Module.End ℚ W) (ab : W × W) : W :=
  ab.1 + (ab.2 + N ab.2)

theorem local_zero (N : Module.End ℚ W) (v : W) :
    boundary N (spill N v) = 0 := by
  simp only [boundary,spill]; module

theorem boundary_turn (N : Module.End ℚ W) (ab : W × W) :
    boundary N (turn N ab) = boundary N ab := by
  simp only [boundary,turn,map_sub]; module

theorem diagonal (N : Module.End ℚ W) (u : W) :
    turn N (u,u) = (u,u) := by
  simp [turn]

theorem cocycle (N : Module.End ℚ W) (v : W) :
    (spill N v).1 - (spill N v).2 = -(2:ℚ) • v - N v := by
  simp only [spill]
  module

end HiggsBlocks
