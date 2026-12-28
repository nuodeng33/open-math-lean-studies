module

public import LogRank.NilFailure

/-! Lift one vertex to its nonconstant monomials, with a zero dummy letter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}


open Jet

def liftPoint (b : ℕ) (x : Z → ℝ) : Key Z b → ℝ :=
  fun w => if w.val.length = 0 then 0 else Jet.eval x w

@[simp] theorem liftPoint_zero (b : ℕ) :
    liftPoint b (0 : Z → ℝ) = 0 := by
  funext w
  by_cases hw : w.val.length = 0
  · simp [liftPoint,hw]
  have he : w ≠ empty Z b := by
    intro h
    rw [h] at hw
    exact hw rfl
  simp [liftPoint,hw,eval_zero,one,he]

end LogRank.NilTest
