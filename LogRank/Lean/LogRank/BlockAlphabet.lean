module

public import LogRank.Messages
public import Mathlib.Tactic.NormNum

/-! A four-letter gadget with two Walsh multipliers. The unscaled multiplier
has a gap off the trivial frequency and is strictly positive everywhere. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


abbrev Letter := Bool × Bool
abbrev Square (n : ℕ) := Fin n → Fin n → Letter

def apart (x y : Letter) : Prop := x.1 ≠ y.1 ∧ x.2 ≠ y.2

def wave (b c : Bool) : ℝ := if b && c then -1 else 1

def atom (s x : Letter) : ℝ := wave s.1 x.1 * wave s.2 x.2

def quiet : Letter := (false,false)

def base (s : Letter) : ℝ :=
  if s = quiet then 1 else if s.1 = s.2 then 1/2 else 3/4

def tilt (s : Letter) : ℝ :=
  if s = quiet then 1/4 else if s.1 = s.2 then 1/2 else -(1/3)

theorem atom_quiet (x : Letter) : atom quiet x = 1 := by simp [atom,quiet,wave]

theorem base_cases (s : Letter) :
    (base s = 1 ∧ tilt s = 1/4) ∨ (0 ≤ base s ∧ base s ≤ 3/4 ∧ |tilt s| ≤ 1/2) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [base,tilt,quiet]

theorem atom_sum (x y : Letter) :
    ∑ s, atom s x * atom s y = if x = y then (4:ℝ) else 0 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fintype.sum_prod_type,atom,wave]

end LogRank.BlockLift
