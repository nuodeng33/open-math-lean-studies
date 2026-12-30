import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

namespace Cross

structure Col where
  r : ℤ
  k : ℤ
  a : ℤ
  b : ℤ

def mukai (x y : Col) := x.a*y.b+x.b*y.a-x.r*y.k-x.k*y.r

def act (s d : ℤ) (x : Col) : Col :=
  ⟨-d*s*x.r-s*x.k-d*s^2*x.a-x.b, x.a, x.r+s*x.a, -x.k-d*s*x.a⟩

def back (s d : ℤ) (x : Col) : Col :=
  ⟨x.a-s*x.k, -x.b-d*s*x.k, x.k, -d*s*x.a+s*x.b+d*s^2*x.k-x.r⟩

def orient (j : Bool) (x : Col) : Col :=
  if j then ⟨-x.r,-x.k,x.a,x.b⟩ else x

theorem back_act (s d : ℤ) (x : Col) : back s d (act s d x) = x := by
  cases x
  unfold act back
  congr 1 <;> dsimp <;> ring

theorem act_back (s d : ℤ) (x : Col) : act s d (back s d x) = x := by
  cases x
  unfold act back
  congr 1 <;> dsimp <;> ring

theorem mukai_act (s d : ℤ) (x y : Col) :
    mukai (act s d x) (act s d y) = mukai x y := by
  simp only [mukai,act]
  ring

theorem invol_orient (j : Bool) (x : Col) : orient j (orient j x) = x := by
  cases j <;> simp [orient]

theorem sign_isom (j : Bool) (x y : Col) :
    mukai (orient j x) (orient j y) = mukai x y := by
  cases j <;> simp [orient,mukai]

end Cross
