module

public import StructureCompetition.PencilSelection.PrefixTable

/-!
# Recover the actual prefix at nonzero octic residue

PAIR-OBSTRUCTION.md §4, (7) and (7a). An alternative to Laurent
division recovers all eight original coefficients from the reduced
columns. The only nonconstant denominator is the octic residue.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def BasisData.delta (M : BasisData) := M.s-M.u
def BasisData.epsilon (M : BasisData) := M.t-M.v

def BasisData.res (M : BasisData) :=
  M.w-M.u*M.epsilon-M.v*M.delta+2*M.delta*M.epsilon

def BasisData.rowOne (M : BasisData) :=
  M.b-M.w*M.delta+M.u*M.v*M.delta

def BasisData.rowTwo (M : BasisData) :=
  M.a-M.v*M.epsilon+M.u^2*M.delta

def BasisData.rowFour (M : BasisData) :=
  (M.delta*M.rowOne+M.epsilon*M.rowTwo-M.u*M.delta*M.w-M.c)/M.res

def BasisData.representative (M : BasisData) : Prefix :=
  ⟨M.delta,M.epsilon,M.u,M.v,M.rowFour,M.w,
    M.rowTwo-(M.delta-M.u)*M.rowFour,M.rowOne-(M.epsilon-M.v)*M.rowFour⟩

def recoveredTable (f g : ℝ[X]) := basisRows (recoveredH f g) (recoveredT f g) 0

def recoveredPrefix (f g : ℝ[X]) := (recoveredTable f g).representative

variable {P : Prefix} {f g : ℝ[X]}

theorem Prefix.table_read (P : Prefix) :
    basisRows P.table.octic P.table.twelve 0 = P.table := by
  simp only [basisRows,BasisData.octic,BasisData.twelve,Prefix.table,coeff_C_mul,coeff_X_pow,coeff_add]
  norm_num

theorem recoveredTable_eq (hs : StandardPair f g) (hf : f ∈ P.V*P.V) (hg : g ∈ P.V*P.V) :
    recoveredTable f g = P.table := by
  obtain ⟨hh,ht⟩ := table_recovery hs hf hg
  rw [recoveredTable,hh,ht,P.table_read]

theorem Prefix.table_res (P : Prefix) : P.table.res = P.h := by
  simp only [BasisData.res,BasisData.epsilon,BasisData.delta,Prefix.table,Prefix.h,Prefix.u,Prefix.v]
  ring

theorem Prefix.table_four (h : P.h ≠ 0) : P.table.rowFour = P.h4 := by
  rw [BasisData.rowFour,Prefix.table_res,div_eq_iff h]
  simp only [BasisData.rowOne,BasisData.rowTwo,BasisData.delta,BasisData.epsilon,Prefix.table,
    Prefix.h,Prefix.u,Prefix.v]
  ring

theorem Prefix.table_inverse (h : P.h ≠ 0) : P.table.representative = P := by
  rw [BasisData.representative,Prefix.table_four h]
  cases P
  simp only [BasisData.rowOne,BasisData.rowTwo,BasisData.delta,BasisData.epsilon,Prefix.table]
  congr 1 <;> ring

theorem recover_prefix (hs : StandardPair f g) (hf : f ∈ P.V*P.V) (hg : g ∈ P.V*P.V)
    (hh : P.h ≠ 0) : recoveredPrefix f g = P := by
  rw [recoveredPrefix,recoveredTable_eq hs hf hg,Prefix.table_inverse hh]

end
end StructureCompetition.PencilSelection
