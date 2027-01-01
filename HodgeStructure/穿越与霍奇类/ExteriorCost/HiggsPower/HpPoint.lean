import HpSwitch
import Mathlib.Tactic.NormNum

namespace HiggsPower

theorem patch :
    let r : ℚ := 2
    let s : ℚ := 3
    let k := root r s 1 0 2
    let X := recoverX r (1+k) 1
    let t := recoverT X (1+k)
    k ≠ 0 ∧ quad r s 1 0 2 ≠ 0 ∧ slope r ≠ 0 ∧ X ≠ 0 ∧
    t ≠ 0 ∧ 4+27*t ≠ 0 ∧ Hit r s t X (1+k) 1 (1+k*2) := by
  dsimp only
  norm_num [Hit,energy,root,dot,slope,quad,recoverX,recoverT,remnant]

end HiggsPower
