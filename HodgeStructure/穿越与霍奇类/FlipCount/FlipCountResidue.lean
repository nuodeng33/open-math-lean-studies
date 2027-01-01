import FlipCountIterate
import Mathlib.Data.ZMod.Basic

namespace FlipCount

theorem step_cast (j a b : ℕ) :
    (step j a b : ZMod 149) = 46*b + (j+4)*(j+1)*(a:ZMod 149) := by
  rw [step,ZMod.natCast_mod]
  push_cast
  rfl

theorem start : (d 0 : ZMod 149) = 1 ∧ (d 1 : ZMod 149) = 46 := by
  rw [initial.1,initial.2]
  push_cast
  exact ⟨rfl, by decide⟩

theorem residue {j a b : ℕ} (ha : (d j : ZMod 149) = (a:ZMod 149))
    (hb : (d (j+1) : ZMod 149) = (b:ZMod 149)) :
    (d (j+2) : ZMod 149) = (step j a b : ZMod 149) := by
  rw [recurrence,step_cast]
  push_cast
  have hm : (145:ZMod 149) = -4 := by decide
  have hl : (-103:ZMod 149) = 46 := by decide
  rw [ha,hb,hm,hl]
  ring

end FlipCount
