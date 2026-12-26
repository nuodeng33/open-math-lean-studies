module

public import TensorFrontiers.TR19.Answer

/-! Kernel-checked examples of the executable branches of the dimension map. -/

@[expose] public section
set_option autoImplicit false
open TensorFrontiers.TR19.Effective

namespace TensorFrontiers.TR19

theorem solve_of_quick {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (h : quick d n = some m) :
    solve n = linear m := by
  rw [solve,dispatch_of_quick h]

theorem solve_of_dispatch {d : ℕ} {n : Fin d → ℕ} {m : ℕ} (h : dispatch d n = some m) :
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

theorem mixed_prefix : solve ![2,3,7,7,7] = linear 258 :=
  solve_of_dispatch (by decide +kernel)

theorem even_four : solve ![6,6,6,6] = linear 168 :=
  solve_of_dispatch (by decide +kernel)

theorem five_tail : solve ![4,5,5,5] = linear 76 :=
  solve_of_dispatch (by decide +kernel)

theorem case_2_3_5_7 : solve ![2,3,5,7] = linear 29 :=
  solve_of_dispatch (by decide +kernel)

theorem case_3_3_5_6 : solve ![3,3,5,6] = linear 41 :=
  solve_of_dispatch (by decide +kernel)

theorem case_3_3_5_7 : solve ![3,3,5,7] = linear 43 :=
  solve_of_dispatch (by decide +kernel)

theorem case_3_3_6_6 : solve ![3,3,6,6] = linear 46 :=
  solve_of_dispatch (by decide +kernel)

theorem case_3_3_6_7 : solve ![3,3,6,7] = linear 50 :=
  solve_of_dispatch (by decide +kernel)

theorem case_5_5_6_7 : solve ![5,5,6,7] = linear 134 :=
  solve_of_dispatch (by decide +kernel)

theorem arithmetic_branch : solve ![5,5,5,5] = arithmetic ![5,5,5,5] := by
  have he : dispatch 4 ![5,5,5,5] = none := by decide +kernel
  rw [solve,he]

end Examples
end TensorFrontiers.TR19
