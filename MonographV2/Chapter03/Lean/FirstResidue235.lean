module
public import FirstResidue
public import CF235.Final
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

/-! The first eleven rows of te0300b with no inverse coordinate.
The last equation j d − 1 is used only while proving the specialization. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.System235
open Residue
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 30000

def invRow := 0x40000000004001000000000000001e

theorem full_list : orig=orig.take 11 ++ [invRow] := by decide +kernel

theorem last_row : unpackSPoly 2502 invRow=[(0,30),(1099511627777,1)] := by decide +kernel

theorem unchanged :
    (orig.take 11).all (fun u => bounded 8 (unpackSPoly 2502 u))=true := by decide +kernel

variable {K : Type} [Field K] [Algebra (ZMod 31) K]

theorem inverse_vanishes (y : ℕ → K) (hy : y 0*y 8=1) :
    evalSPoly 9 y (unpackSPoly 2502 invRow)=0 := by
  have hc : (31:K)=0 := by
    have h : (31:ZMod 31)=0 := by decide +kernel
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap (ZMod 31) K) h
  rw [last_row]
  norm_num [evalSPoly,evalMKey]
  linear_combination hy+hc

theorem te0300b_d_zero (x : ℕ → K)
    (ha : ∀ u∈orig.take 11, evalSPoly 8 x (unpackSPoly 2502 u)=0) :
    x 0=0 := by
  by_contra h
  let y (i : ℕ) := if i=8 then (x 0)⁻¹ else x i
  have e (i : ℕ) (hi : i<8) : y i=x i := ite_eq_right (by omega)
  have h0 : y 0*y 8=1 := by simp [y,h]
  apply no_root y _ sys235_reflection_tenth_complete_te0300b_d_unit_ideal
  intro u hu
  rw [full_list,List.mem_append,List.mem_singleton] at hu
  rcases hu with hu|rfl
  · have hb := List.all_eq_true.mp unchanged u hu
    rw [extend_rows x y 8 e _ hb,ha u hu]
  · exact inverse_vanishes _ h0

/-- In particular one can take R to be a characteristic-zero valuation
ring at 31 and φ its residue map. The original direction lies in R. -/
theorem te0300b_d_reduces {R : Type} [CommRing R] [CharZero R]
    (φ : R →+* K) (x : ℕ → R)
    (ha : ∀ u∈orig.take 11, evalSPoly 8 x (unpackSPoly 2502 u) ∈ RingHom.ker φ) :
    x 0 ∈ RingHom.ker φ := by
  apply te0300b_d_zero (φ ∘ x)
  intro u hu
  rw [map_row]
  exact ha u hu

#print axioms unchanged
#print axioms inverse_vanishes
#print axioms te0300b_d_zero
#print axioms te0300b_d_reduces
end
end MultiplicationBudget.BReflection.System235
