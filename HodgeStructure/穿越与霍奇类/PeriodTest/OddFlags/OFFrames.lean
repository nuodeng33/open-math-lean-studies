import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace OddFlags

variable {A : Type} [Ring A]

abbrev Mat (A : Type) := Matrix (Fin 2) (Fin 2) A
def upper (x r y : A) : Mat A := !![x,r;0,y]
def first (x y f : A) : Mat A := !![y,0;f,x]
def col (x y : A) : Mat A := !![x,0;y,0]
def row (x y : A) : Mat A := !![x,y;0,0]

theorem product (X Y : Mat A) (i j : Fin 2) :
    (X*Y) i j = X i 0*Y 0 j + X i 1*Y 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

def differential {R : Type} [Ring R] (a b : R × R) : R × R :=
  (a.1*b.1, a.1*b.2 + a.2*b.1)

def kernel (B f : A) : Mat A × Mat A :=
  (col 1 0, col (-B) (-f))

def quotient (F a : A) : Mat A × Mat A :=
  (row 0 1, row F a)

def frame (a B f : A) : Mat A × Mat A :=
  (1, -first a B f)

theorem vanish (a B f : A) :
    differential (quotient f a) (kernel B f) = (0,0) := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [quotient,kernel,differential,row,col]

theorem quotient_frame (a B f : A) :
    differential (quotient f a) (frame a B f) = (row 0 1,0) := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [quotient,frame,differential,row,first]

theorem frame_kernel (a B f : A) :
    differential (frame a B f) (col 1 0,0) = kernel B f := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [frame,kernel,differential,col,first]

theorem pencil (a B f : A) :
    differential (row f a,0) (kernel B f) =
     (row f 0, row (-(a*f+f*B)) 0) := by
  apply Prod.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [kernel,differential,col,row,add_comm]

theorem data (a B f : A) :
    differential (quotient f a) (kernel B f) = (0,0) ∧
    differential (quotient f a) (frame a B f) = (row 0 1,0) ∧
    differential (frame a B f) (col 1 0,0) = kernel B f ∧
    differential (row f a,0) (kernel B f) =
      (row f 0, row (-(a*f+f*B)) 0) :=
  ⟨vanish a B f, quotient_frame a B f, frame_kernel a B f, pencil a B f⟩

end OddFlags
