module

public import StructureCompetition.BinaryForms.Determinant

/-! The angular derivative as a homogeneous form, and its exact skew identity for the Bombieri pairing. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

def edge (d : ℕ) (P : ℝ[X]) := X*(derivative P)-(d:ℝ) • P

def rotor (d : ℕ) (P : ℝ[X]) := derivative P + X*edge d P

theorem edge_coeff (d : ℕ) (P : ℝ[X]) (i : ℕ) :
    (edge d P).coeff i = ((i:ℝ)-d)*P.coeff i := by
  rw [edge,coeff_sub,smul_eq_C_mul,coeff_C_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul,coeff_derivative]
    push_cast
    ring

theorem edge_zero (h : Form d P) {i : ℕ} (hi : d≤ i) : (edge d P).coeff i=0 := by
  rw [edge_coeff]
  rcases hi.eq_or_lt with rfl|ht
  · rw [sub_self,zero_mul]
  rw [h.coeff_zero ht,mul_zero]

theorem Form.rotor (h : Form d P) : Form d (rotor d P) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  rw [BinaryForms.rotor,coeff_add,coeff_X_mul,edge_zero h (by omega),coeff_derivative,
    h.coeff_zero (by omega),zero_mul,add_zero]

theorem edge_adjoint (d : ℕ) (P Q : ℝ[X]) (h : Form d Q) :
    pair d (X*edge d P) Q = - pair d P (derivative Q) := by
  rw [pair,pair,Finset.sum_range_succ',Finset.sum_range_succ]
  rw [coeff_X_mul_zero,zero_mul,zero_div,add_zero,coeff_derivative Q d,
    h.coeff_zero (Nat.lt_succ_self d),zero_mul,mul_zero,zero_div,add_zero]
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have ht : i<d := Finset.mem_range.mp hi
  have h₁ : 0<(d.choose i:ℝ) := by exact_mod_cast Nat.choose_pos ht.le
  have h₂ : 0<(d.choose (i+1):ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hv := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_succ_right_eq d i)
  push_cast [Nat.cast_sub ht.le] at hv
  rw [coeff_X_mul,edge_coeff,coeff_derivative]
  field_simp
  linarith only [congrArg (fun t => P.coeff i*Q.coeff (i+1)*t) hv]

theorem skew_identity (hp : Form d P) (hq : Form d Q) :
    pair d (rotor d P) Q= -pair d P (rotor d Q) := by
  rw [rotor,rotor,pair_add,pair_add_right,edge_adjoint d P Q hq,
    pair_comm d P (X*edge d Q),edge_adjoint d Q P hp,pair_comm d Q (derivative P)]
  ring

theorem rotation_energy (h : Form d P) :
    pair d P (rotor d (rotor d P))= -energy d (rotor d P) := by
  have e := skew_identity h h.rotor
  rw [energy,e,neg_neg]

end
end StructureCompetition.BinaryForms
