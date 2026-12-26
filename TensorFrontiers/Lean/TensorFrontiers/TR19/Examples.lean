module

public import TensorFrontiers.TR19.Answer

/-! Kernel-checked examples of the executable branches of the dimension map. -/

@[expose] public section
set_option autoImplicit false
open TensorFrontiers.TR19.Effective

namespace TensorFrontiers.TR19

theorem solve_of_quick {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (h : quick d n = some m) :
    solve n = linear m := by
  rw [solve,h]

namespace Examples

set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

theorem five : solve ![5,5,5] = linear 19 :=
  solve_of_quick (by decide +kernel)

theorem six : solve ![6,6,6] = linear 28 :=
  solve_of_quick (by decide +kernel)

theorem long : solve ![4,102,102] = linear 404 :=
  solve_of_quick (by decide +kernel)

theorem very_long : solve ![4,1000000000002,1000000000002] = linear 4000000000004 :=
  solve_of_quick (by decide +kernel)

theorem fourteen : solve ![8,14,14] = linear 100 :=
  solve_of_quick (by decide +kernel)

theorem near : solve ![8,15,15] = linear 113 :=
  solve_of_quick (by decide +kernel)

theorem four : solve ![7,7,7,7] = linear 301 :=
  solve_of_quick (by decide +kernel)

theorem raised : solve ![2,5,5,6] = linear 42 :=
  solve_of_quick (by decide +kernel)

theorem final_axis : solve ![2,3,4,5,120] = linear 120 :=
  solve_of_quick (by decide +kernel)

theorem arithmetic_branch : solve ![5,5,5,5] = arithmetic ![5,5,5,5] := by
  have he : quick 4 ![5,5,5,5] = none := by decide +kernel
  rw [solve,he]

end Examples
end TensorFrontiers.TR19
