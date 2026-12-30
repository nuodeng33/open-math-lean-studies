import KSFinalDyEndpoint
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Eight


abbrev Table := Fin 3 → Fin 3 → ℤ

def branches : Fin 3 → Fin 4 → ℤ :=
  ![![10,2,4,0],![4,8,4,0],![0,0,6,10]]

def residue : Fin 4 → ℤ := ![1,5,7,3]

def weight8 (i : Fin 3) (v : ℤ) :=
  (∑ j : Fin 4, branches i j*(8-2*((v*residue j)%8))) / 8

theorem input (i : Fin 3) :
    ∑ j, branches i j=16 ∧
    8∣∑ j, branches i j*residue j ∧
    weight8 i 1=(![4,-2,-2] : Fin 3→ℤ) i ∧
    weight8 i 5=(![0,6,-6] : Fin 3→ℤ) i ∧
    weight8 i 2=(![4,4,-8] : Fin 3→ℤ) i ∧
    weight8 i 4=0 := by
  fin_cases i <;> norm_num [branches,residue,weight8,Fin.sum_univ_succ,Int.dvd_iff_emod_eq_zero]

theorem primitive (i : Fin 3) :
    |weight8 i 1| ≠ |weight8 i 5| ∧
      ∀ v∈({1,5,2}:Finset ℤ), |weight8 i v|≤10 := by
  obtain ⟨_,_,h1,h5,h2,_⟩ := input i
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rw [h1,h5]; fin_cases i <;> norm_num
  rintro v (rfl|rfl|rfl)
  · rw [h1];fin_cases i <;> norm_num
  · rw [h5];fin_cases i <;> norm_num
  rw [h2];fin_cases i <;> norm_num

def physical (T : Table) (shift : Bool) :=
  ∑ i, (weight8 i (if shift then 5 else 1)*T i 0 +
    weight8 i (if shift then 1 else 5)*T i 1 + weight8 i 2*T i 2)

def U (T : Table) (i : Fin 3) := T i 0+T i 1+2*T i 2
def V (T : Table) (i : Fin 3) := T i 0-T i 1

def valid (T : Table) :=
  U T 0+U T 1=2*U T 2 ∧ V T 0+V T 2=2*V T 1

theorem conditions (T : Table) :
    physical T false=0 ∧ physical T true=0 ↔ valid T := by
  obtain ⟨_,_,a,b,c,_⟩ := input 0
  obtain ⟨_,_,d,e,f,_⟩ := input 1
  obtain ⟨_,_,g,h,i,_⟩ := input 2
  norm_num [physical,valid,U,V,Fin.sum_univ_succ,a,b,c,d,e,f,g,h,i]
  omega

end Eight

end Dyadic
end
end KSFinal
