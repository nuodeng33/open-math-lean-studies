module

public import TensorFrontiers.TR19.Hopf.Many.Statement

/-! Four trilinear outputs sharing one argument, with all six pairwise
orthogonality constraints on their second arguments. -/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.FourNine

open Hopf

def sizes : Fin 9 → ℕ := ![5,2,3,4,5,6,6,6,6]

def yi (i : Fin 4) : Fin 9 := ⟨i.val + 1, by omega⟩

def zi (i : Fin 4) : Fin 9 := ⟨i.val + 5, by omega⟩

def left : Fin 6 → Fin 4 := ![0,0,0,1,1,2]

def right : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

def outputRule (i : Fin 4) : Many.Rule 9 :=
  fun j => (j == 0 || j == yi i || j == zi i)

def dotRule (i : Fin 6) : Many.Rule 9 :=
  fun j => (j == yi (left i) || j == yi (right i))

def rule (t : Fin 34) : Many.Rule 9 :=
  if h : t.val < 28 then outputRule ⟨t.val / 7,by omega⟩
  else dotRule ⟨t.val - 28,by omega⟩

end TensorFrontiers.TR19.FourNine
