import HodgeWindowFlat

namespace HodgeWindow

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {I : Type*}

variable (D : Operators K V I) (F : Submodule K V)

theorem substart (j : ℕ) : chain D F j ≤ F := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (subchain D F j).trans ih

theorem again (j : ℕ) (h : chain D F (j+1) = chain D F j) :
    chain D F (j+2) = chain D F (j+1) := congrArg (cut D) h

open Module

variable [FiniteDimensional K V]

theorem pay_drop (j : ℕ) (hne : chain D F (j+1) ≠ chain D F j) :
    finrank K (chain D F (j+1)) + j + 1 ≤ finrank K F := by
  induction j with
  | zero =>
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (subchain D F 0) hne)
    exact hlt
  | succ j ih =>
    have ha := ih (fun e => hne (again D F j e))
    have hb := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (subchain D F (j+1)) hne)
    omega

theorem stop (j : ℕ) (hj : finrank K F ≤ j) :
    chain D F (j+1) = chain D F j := by
  by_contra he
  have := pay_drop D F j he
  omega

noncomputable def fixed := chain D F (finrank K F)

theorem fixed_step {x : V} (hx : x ∈ fixed D F) (i : I) : D.pull i x ∈ fixed D F := by
  have h : x ∈ chain D F (finrank K F + 1) := by rwa [stop D F _ le_rfl]
  exact ((keep D F _).mp h).2 i

end HodgeWindow
