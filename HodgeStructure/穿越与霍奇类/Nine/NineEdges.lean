import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace NineTable

abbrev V := Fin 8
abbrev Edge := Fin 12

/-- Two full supports, four codimension two supports and two intersections. -/
def src : Edge → V := ![6,6,2,2,5,5,0,0,1,1,3,4]
def dst : Edge → V := ![2,5,0,1,0,1,3,4,3,4,7,7]

def div8 (f : Edge → ℤ) : V → ℤ :=
  ![f 6+f 7-f 2-f 4, f 8+f 9-f 3-f 5, f 2+f 3-f 0, f 10-f 6-f 8,
    f 11-f 7-f 9, f 4+f 5-f 1, f 0+f 1, -f 10-f 11]

def levels : V → ℕ := ![2,2,1,3,3,1,0,4]
def step : Edge → ℤ := ![1,-1,1,1,1,1,1,1,-1,-1,1,-1]

theorem grading : ∀ e, levels (dst e) = levels (src e)+1 := by decide

theorem connect (u : V → ℤ) (h : ∀ e, u (src e) = u (dst e)) :
    ∀ i, u i = u 0 := by
  have a : u 6 = u 2 := h 0
  have b : u 2 = u 0 := h 2
  have c : u 2 = u 1 := h 3
  have d : u 5 = u 0 := h 4
  have e : u 0 = u 3 := h 6
  have f : u 0 = u 4 := h 7
  have g : u 3 = u 7 := h 10
  intro i
  fin_cases i <;> simp_all

set_option maxHeartbeats 800000 in
theorem incidence (f : Edge → ℤ) (u : V → ℤ) :
    ∑ i, div8 f i * u i = ∑ j, f j * (u (src j) - u (dst j)) := by
  simp [Fin.sum_univ_succ,src,dst,div8]
  ring

end NineTable
