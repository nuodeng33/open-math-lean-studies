import Mathlib.Tactic.IntervalCases
import QuadBlock0
import QuadBlock1
import QuadBlock2
import QuadBlock3
import QuadBlock4

noncomputable section
namespace FourEnds

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {v : ℕ → ℕ → V}

theorem small (h : Rows v) (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) : v i j = 0 := by
  interval_cases i <;> interval_cases j
  · exact Block0.base0 h
  · exact Block1.base0 h
  · exact Block2.base0 h
  · exact Block3.base0 h
  · exact Block4.base0 h
  · exact Block1.base1 h
  · exact Block2.base1 h
  · exact Block3.base1 h
  · exact Block4.base1 h
  · exact Block0.base1 h
  · exact Block2.base2 h
  · exact Block3.base2 h
  · exact Block4.base2 h
  · exact Block0.base2 h
  · exact Block1.base2 h
  · exact Block3.base3 h
  · exact Block4.base3 h
  · exact Block0.base3 h
  · exact Block1.base3 h
  · exact Block2.base3 h
  · exact Block4.base4 h
  · exact Block0.base4 h
  · exact Block1.base4 h
  · exact Block2.base4 h
  · exact Block3.base4 h

theorem all_zero (h : Rows v) (i j : ℕ) (hi : i+j ≤ 24) : v i j = 0 :=
  exhausted h (small h) i j hi

end FourEnds
end