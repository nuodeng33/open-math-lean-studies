module

public import StructureCompetition.PencilSelection.Prefix
public import Mathlib.Tactic.ComputeDegree

/-! PREFIX-CONTACT. The prescribed space and its three highest normalized basis polynomials. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

structure Parameters where
  u : ℝ
  v : ℝ
  w : ℝ

variable (θ : Parameters) {p q : ℝ[X]}

def missing : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := p.coeff 3 - θ.u*p.coeff 4 - θ.v*p.coeff 5 - θ.w*p.coeff 6
  map_add' p q := by simp;ring
  map_smul' a p := by simp [smul_eq_C_mul];ring

def space : Reg where
  carrier := {p | p.natDegree ≤ 6 ∧ missing θ p = 0}
  add_mem' := fun {p q} hp hq =>
    ⟨(natDegree_add_le p q).trans (max_le hp.1 hq.1),by rw [map_add,hp.2,hq.2,add_zero]⟩
  zero_mem' := ⟨by simp,map_zero _⟩
  smul_mem' := fun t p hp =>
    ⟨(natDegree_smul_le ..).trans hp.1,by rw [map_smul,hp.2,smul_zero]⟩

lemma mem_space : p ∈ space θ ↔ p.natDegree ≤ 6 ∧ missing θ p = 0 := Iff.rfl

lemma space_bound : bounded (space θ) 6 := fun _ hp => ((mem_space _).mp hp).1

lemma small_mem (h : p.natDegree ≤ 2) : p ∈ space θ := by
  refine (mem_space _).mpr ⟨h.trans (by decide),?_⟩
  simp [missing,coeff_eq_zero_of_natDegree_lt (show p.natDegree < 3 by omega),
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < 4 by omega),
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < 5 by omega),
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < 6 by omega)]

def A : ℝ[X] := X^4 + C θ.u*X^3
def B : ℝ[X] := X^5 + C θ.v*X^3
def S : ℝ[X] := X^6 + C θ.w*X^3

lemma A_mem : A θ ∈ space θ := by
  apply (mem_space _).mpr
  constructor
  · unfold A;compute_degree!
  norm_num [A,missing,coeff_X_pow]

lemma B_mem : B θ ∈ space θ := by
  apply (mem_space _).mpr
  constructor
  · unfold B;compute_degree!
  norm_num [B,missing,coeff_X_pow]

lemma S_mem : S θ ∈ space θ := by
  apply (mem_space _).mpr
  constructor
  · unfold S;compute_degree!
  norm_num [S,missing,coeff_X_pow]

lemma one_mem : (1:ℝ[X]) ∈ space θ := small_mem θ (by simp)
lemma X_mem : (X:ℝ[X]) ∈ space θ := small_mem θ (by simp)
lemma square_mem : (X^2:ℝ[X]) ∈ space θ := small_mem θ (by simp)

end
end StructureCompetition.PrefixFamilies
