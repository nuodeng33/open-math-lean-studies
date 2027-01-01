import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace TwinContact
variable {R : Type*} [CommRing R]
abbrev Cell (R : Type*) := Matrix (Fin 2) (Fin 2) R
def level (q i : ℕ) := min (i+1) (2*q-1-i)

def diagY (x h : R) (q i : ℕ) : Cell R :=
  !![0,h*x^(2*q-level q i);x^(level q i),0]

def leftQ (x h : R) (q i : ℕ) : Cell R :=
  if i+1<q then !![h*x,0;0,-h]
  else if i+1=q then !![0,h*x;-1,0]
  else !![-h,0;0,h*x]

def rightP (x h : R) (q i : ℕ) : Cell R :=
  if i+1<q then !![1,0;0,x]
  else if i+1=q then !![0,h*x;1,0]
  else !![x,0;0,1]

def diagD (h : R) (q i : ℕ) : Cell R :=
  if i=0 ∨ i+2=2*q then !![0,h;0,0] else 0

def turn (x h : R) (q i : ℕ) : Cell R :=
  if i+1≤q then !![x*h,0;0,-(x*h)]
  else !![-(x*h),0;0,x*h]

theorem turn_in (x h : R) (q i : ℕ) :
    leftQ x h q i * rightP x h q i = turn x h q i := by
  unfold leftQ rightP turn
  split_ifs <;> first | omega | (rw [Matrix.mul_fin_two]; apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> simp <;> ring)

theorem turn_out (x h : R) (q i : ℕ) :
    rightP x h q i * leftQ x h q i = turn x h q (i+1) := by
  unfold leftQ rightP turn
  split_ifs <;> first | omega | (rw [Matrix.mul_fin_two]; apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> simp <;> ring)

theorem trace_turn (x h : R) (q i : ℕ) :
    Matrix.trace (turn x h q i) = 0 := by
  unfold turn
  split <;> simp [Matrix.trace,Fin.sum_univ_two]

theorem square_y (x h : R) (q i : ℕ) :
    diagY x h q i * diagY x h q i = (h*x^(2*q)) • (1:Cell R) := by
  have e := Nat.sub_add_cancel (show level q i ≤ 2*q by unfold level; omega)
  have v : x^(2*q-level q i)*x^(level q i)=x^(2*q) := by rw [←pow_add,e]
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [diagY,Matrix.mul_apply,Fin.sum_univ_two,smul_eq_mul] <;> rw [←v] <;> ring

end TwinContact
