module

public import StructureCompetition.PencilSelection.Families

/-! The fixed flag and the exact polynomial data of THREE-SHARED §§1 and 5. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

def P : Prefix := ⟨0,0,1,0,0,1,0,0⟩

abbrev L := P.L
abbrev H := P.H
abbrev T := P.T
abbrev V := P.V

def R : ℝ[X] := H + X^2 + X
def A : ℝ[X] := T^2 - (1/4 : ℝ) • R^2
def G : ℝ[X] := T*R + L*X^2

abbrev W : Reg := P.plane A G

theorem L_eq : L = X^4 := by simp [L,P,Prefix.L,quartic]

theorem H_eq : H = X^8 + X^6 + X^3 := by
  simp [H,P,Prefix.H,add_assoc]

theorem residual : P.h = 1 := by norm_num [P,Prefix.h,Prefix.u,Prefix.v]

lemma mem_H : H ∈ V := U_le_V P (H_mem P)
lemma mem_T : T ∈ V := T_mem P
lemma mem_L : L ∈ V := early_le_V P (L_mem P)
lemma mem_X : (X:ℝ[X]) ∈ V := early_le_V P early_X
lemma mem_X2 : (X^2:ℝ[X]) ∈ V := early_le_V P early_X2
lemma mem_R : R ∈ V := V.add_mem (V.add_mem mem_H mem_X2) mem_X

lemma A_square : A ∈ V*V := by
  rw [A,pow_two,pow_two]
  exact (V*V).sub_mem (mul_mem_mul mem_T mem_T)
    ((V*V).smul_mem _ (mul_mem_mul mem_R mem_R))

lemma G_square : G ∈ V*V :=
  (V*V).add_mem (mul_mem_mul mem_T mem_R) (mul_mem_mul mem_L mem_X2)

theorem R_degree : R.natDegree = 8 := by
  rw [R,H_eq]
  compute_degree!

theorem R_monic : R.Monic := by
  rw [R,add_assoc]
  apply (monic_H P).add_of_left
  apply degree_lt_degree
  rw [degree_H]
  compute_degree!

lemma lower_A : ((1/4:ℝ) • R^2).natDegree < (T^2).natDegree := by
  apply lt_of_le_of_lt (natDegree_smul_le _ _)
  rw [natDegree_pow,natDegree_pow,R_degree,degree_T]
  decide

lemma lower_G : (L*X^2).natDegree < (T*R).natDegree := by
  apply lt_of_le_of_lt natDegree_mul_le
  rw [(monic_T P).natDegree_mul R_monic,R_degree,degree_L,degree_T,natDegree_X_pow]
  decide

theorem A_monic : A.Monic :=
  ((monic_T P).pow 2).sub_of_left (degree_lt_degree lower_A)

theorem G_monic : G.Monic :=
  ((monic_T P).mul R_monic).add_of_left (degree_lt_degree lower_G)

theorem A_degree : A.natDegree = 24 := by
  rw [A,natDegree_sub_eq_left_of_natDegree_lt lower_A,natDegree_pow,degree_T]

theorem G_degree : G.natDegree = 20 := by
  rw [G,natDegree_add_eq_left_of_natDegree_lt lower_G,(monic_T P).natDegree_mul R_monic,
    degree_T,R_degree]

def Q : Pencil where
  P := P
  F := A
  G := G
  residual := by rw [residual]; exact one_ne_zero
  first_sq := A_square
  second_sq := G_square
  first_monic := A_monic
  second_monic := G_monic
  first_degree := A_degree
  second_degree := G_degree

theorem W_rank : finrank ℝ W = 8 := rank_plane P A_degree G_degree

theorem W_bound : bounded W 24 :=
  bounded_augment (bounded_augment (bounded_mono (bounded_V P) (by decide))
    (G_degree.le.trans (by decide))) A_degree.le

theorem individual_W (p : ℝ[X]) (hp : p ∈ W) :
    ∃ S, Program initial 6 S ∧ V ≤ S ∧ p ∈ S :=
  individually_six P Q.residual A_square G_square hp

end

end StructureCompetition.ThreeShared
