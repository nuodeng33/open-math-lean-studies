import PoolExact

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Eight := Fin 8
abbrev FormEight := Matrix Eight Eight ℤ

def rootG : FormEight := !![2,0,0,0,0,-1,0,0;
    0,2,-1,0,0,0,0,0;
    0,-1,2,-1,0,0,0,0;
    0,0,-1,2,-1,0,0,0;
    0,0,0,-1,2,-1,0,0;
    -1,0,0,0,-1,2,-1,0;
    0,0,0,0,0,-1,2,-1;
    0,0,0,0,0,0,-1,2]

def rootU : FormEight := !![8,3,6,9,12,15,10,5;
    3,2,3,4,5,6,4,2;
    6,3,6,8,10,12,8,4;
    9,4,8,12,15,18,12,6;
    12,5,10,15,20,24,16,8;
    15,6,12,18,24,30,20,10;
    10,4,8,12,16,20,14,7;
    5,2,4,6,8,10,7,4]

def rootK : FormEight := !![1,0,0,0,0,-1,0,0;
    0,1,-1,0,0,0,0,0;
    0,0,1,-1,0,0,0,0;
    0,0,0,1,-1,0,0,0;
    0,0,0,0,1,-1,0,0;
    0,0,0,0,0,1,-1,0;
    0,0,0,0,0,0,1,-1;
    0,0,0,0,0,0,0,1]

def rootZ : FormEight := !![2,0,2,0,0,2,-2,0;
    0,-4,0,0,0,0,0,0;
    -2,2,2,2,0,0,0,0;
    0,0,0,-4,0,0,0,0;
    0,0,-2,2,2,2,0,0;
    0,0,0,0,0,-4,0,0;
    0,0,0,0,-2,2,2,2;
    0,0,0,0,0,0,0,-4]

set_option maxHeartbeats 2400000
set_option maxRecDepth 2400
set_option synthInstance.maxHeartbeats 520000

theorem unimodular : rootG * rootU = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem is_even : rootG = rootK + rootKᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem eight_choices : rootZ * rootZᵀ = (8:ℤ) • rootG := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem nonzero_col (i : Eight) : rootZ.col i ≠ 0 := by
  have h : ∀ j : Eight, ∃ k : Eight, rootZ k j ≠ 0 := by decide +kernel
  obtain ⟨k,hk⟩ := h i
  exact fun he => hk (congrFun he k)

end
end TestCost
