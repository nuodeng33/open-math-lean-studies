module

public import StructureCompetition.PencilSelection.SeedMargins

/-!
# The explicit reduced columns of a centered prefix

PAIR-OBSTRUCTION.md §4. Read the ten-row inverse back in the original
prefix parameters. The removed degree-eight coefficient of T is
h₄ + h₆ d. Its subtraction also changes rows 6, 5 and 3.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Prefix.table (P : Prefix) : BasisData :=
  let r := P.h4+P.h6*P.d
  ⟨P.h6+P.d,P.h5+P.e,P.h3+P.h6*P.e+P.h5*P.d,0,P.h6,P.h5,P.h3,
    P.h2+P.h4*P.d+P.h5*P.e-r*P.h6,
    P.h1+P.h3*P.d+P.h4*P.e-r*P.h5,
    P.h1*P.d+P.h2*P.e-r*P.h3⟩

theorem BasisData.reduced (d : BasisData) : ReducedBasis d.octic d.twelve := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [aligned_iff]
    constructor
    · unfold BasisData.octic
      compute_degree
    norm_num [BasisData.octic,coeff_C_mul,coeff_X_pow]
  · norm_num [BasisData.octic,coeff_C_mul,coeff_X_pow]
  · norm_num [cleared,BasisData.octic,coeff_C_mul,coeff_X_pow]
  · rw [aligned_iff]
    constructor
    · unfold BasisData.twelve
      compute_degree
    norm_num [BasisData.twelve,coeff_C_mul,coeff_X_pow]
  · norm_num [BasisData.twelve,coeff_C_mul,coeff_X_pow]
  · norm_num [BasisData.twelve,coeff_C_mul,coeff_X_pow]
  norm_num [cleared,BasisData.twelve,coeff_C_mul,coeff_X_pow]

theorem Prefix.table_H (P : Prefix) : P.H-P.table.octic ∈ early := by
  convert early.add_mem (early.add_mem (mul_C_mem P.h4 early_X4)
    (mul_C_mem P.h2 early_X2)) (mul_C_mem P.h1 early_X) using 1
  simp only [Prefix.H,Prefix.table,BasisData.octic]
  ring

theorem Prefix.table_T (P : Prefix) :
    P.T-P.table.twelve ∈ augment early P.table.octic := by
  have he := early.add_mem (mul_C_mem (P.h3*P.e+P.h2*P.d) early_X4)
    (mul_C_mem (P.h1*P.e) early_X2)
  refine mem_augment.mpr ⟨_,he,P.h4+P.h6*P.d,?_⟩
  simp only [Prefix.T,Prefix.H,Prefix.L,quartic,Prefix.table,BasisData.octic,
    BasisData.twelve,smul_eq_C_mul,map_mul,map_sub,map_add]
  ring

theorem Prefix.table_space (P : Prefix) :
    P.V = basisSpace P.table.octic P.table.twelve := by
  rw [Prefix.V,Prefix.U,augment_eq P.table_H,augment_eq P.table_T]

theorem table_recovery {P : Prefix} {f g : ℝ[X]} (hs : StandardPair f g)
    (hf : f ∈ P.V*P.V) (hg : g ∈ P.V*P.V) :
    recoveredH f g = P.table.octic ∧ recoveredT f g = P.table.twelve := by
  rw [P.table_space] at hf hg
  exact P.table.reduced.recover hs hf hg

end
end StructureCompetition.PencilSelection
