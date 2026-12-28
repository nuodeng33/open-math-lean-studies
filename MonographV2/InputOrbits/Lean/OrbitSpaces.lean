import OrbitZeroAffine
import Mathlib.Tactic

/-! The actual two eight-dimensional readout spaces and the fourteen-dimensional
monomial readout space in Section 10.5.2. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000

def spaceA : Reg where
  carrier := {p | OrbitZero.A p}
  zero_mem' := by simp [OrbitZero.A]
  add_mem' := by
    rintro p q ⟨d,l,m,n⟩ ⟨e,r,s,t⟩
    refine ⟨(natDegree_add_le ..).trans (max_le d e),?_,?_,?_⟩
    all_goals simp only [coeff_add,l,m,n,r,s,t]
    all_goals ring
  smul_mem' := by
    rintro a p ⟨d,l,m,n⟩
    refine ⟨(natDegree_smul_le ..).trans d,?_,?_,?_⟩
    all_goals simp only [smul_eq_C_mul,coeff_C_mul,l,m,n]
    all_goals ring

theorem memA (p : ℝ[X]) : p ∈ spaceA ↔ OrbitZero.A p := Iff.rfl
theorem boundA : bounded spaceA 10 := fun p h => ((memA p).mp h).1

def spaceB : Reg where
  carrier := {p | OrbitZero.B p}
  zero_mem' := by simp [OrbitZero.B]
  add_mem' := by
    rintro p q ⟨d,l,m,n⟩ ⟨e,r,s,t⟩
    refine ⟨(natDegree_add_le ..).trans (max_le d e),?_,?_,?_⟩
    all_goals simp only [coeff_add,l,m,n,r,s,t]
    all_goals ring
  smul_mem' := by
    rintro a p ⟨d,l,m,n⟩
    refine ⟨(natDegree_smul_le ..).trans d,?_,?_,?_⟩
    all_goals simp only [smul_eq_C_mul,coeff_C_mul,l,m,n]
    all_goals ring

theorem memB (p : ℝ[X]) : p ∈ spaceB ↔ OrbitZero.B p := Iff.rfl
theorem boundB : bounded spaceB 10 := fun p h => ((memB p).mp h).1

def spaceS : Reg where
  carrier := {p | OrbitZero.S p}
  zero_mem' := by simp [OrbitZero.S]
  add_mem' := by
    rintro p q ⟨d,l,m,n⟩ ⟨e,r,s,t⟩
    refine ⟨(natDegree_add_le ..).trans (max_le d e),?_,?_,?_⟩
    all_goals simp only [coeff_add,l,m,n,r,s,t]
    all_goals ring
  smul_mem' := by
    rintro a p ⟨d,l,m,n⟩
    refine ⟨(natDegree_smul_le ..).trans d,?_,?_,?_⟩
    all_goals simp only [smul_eq_C_mul,coeff_C_mul,l,m,n]
    all_goals ring

theorem memS (p : ℝ[X]) : p ∈ spaceS ↔ OrbitZero.S p := Iff.rfl
theorem boundS : bounded spaceS 16 := fun p h => ((memS p).mp h).1

def H : ℝ[X] := X^6 - C 2*X^4
def L : ℝ[X] := X^8 + X^7
def P : ℝ[X] := X^9 - X^7
def Q : ℝ[X] := X^10 + X^7

def basisA : Fin 8 → ℝ[X] := ![1,X,X^2,X^3,H,X^8,X^9,X^10]
def basisB : Fin 8 → ℝ[X] := ![1,X,X^2,X^4,X^6,L,P,Q]
def expS : Fin 14 → ℕ := ![0,1,2,3,4,5,7,8,10,12,13,14,15,16]
def basisS (i : Fin 14) : ℝ[X] := X ^ expS i

def comb {n : ℕ} (b : Fin n → ℝ[X]) (x : Fin n → ℝ) : ℝ[X] := ∑ i, C (x i) * b i

lemma comb_mem {n : ℕ} {V : Reg} {b : Fin n → ℝ[X]} (h : ∀ i, b i ∈ V) (x : Fin n → ℝ) :
    comb b x ∈ V := V.sum_mem fun i _ => mul_C_mem _ (h i)

theorem basisA_mem (i : Fin 8) : basisA i ∈ spaceA := by
  rw [memA]
  fin_cases i <;> norm_num [basisA,OrbitZero.A,H,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
  compute_degree!

theorem basisB_mem (i : Fin 8) : basisB i ∈ spaceB := by
  rw [memB]
  fin_cases i <;> norm_num [basisB,OrbitZero.B,L,P,Q,coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_one]
  all_goals compute_degree!

theorem basisS_mem (i : Fin 14) : basisS i ∈ spaceS := by
  rw [memS]
  fin_cases i <;> norm_num [basisS,expS,OrbitZero.S,coeff_X_pow,coeff_X,coeff_one]

#print axioms basisA_mem
#print axioms basisB_mem
#print axioms basisS_mem
end
end MF25.FullOrbit
