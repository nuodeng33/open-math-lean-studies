module

public import StructureCompetition.ThreeShared.Pair
public import StructureCompetition.ThreeShared.SharedCost

/-! The separate finite continuation at exact degrees 44 and 56. The fifth square cannot contribute either direction. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

def Y : ℝ[X] := A*G
def N : ℝ[X] := T*Y
def Z : ℝ[X] := A*H

abbrev K : Reg := augment W Y
abbrev J : Reg := augment K N

theorem Y_monic : Y.Monic := A_monic.mul G_monic
theorem N_monic : N.Monic := (monic_T P).mul Y_monic
theorem Z_monic : Z.Monic := A_monic.mul (monic_H P)

theorem Y_degree : Y.natDegree = 44 := by
  rw [Y,A_monic.natDegree_mul G_monic,A_degree,G_degree]

theorem N_degree : N.natDegree = 56 := by
  rw [N,(monic_T P).natDegree_mul Y_monic,degree_T,Y_degree]

theorem Z_degree : Z.natDegree = 32 := by
  rw [Z,A_monic.natDegree_mul (monic_H P),A_degree,degree_H]

theorem K_bound : bounded K 44 :=
  bounded_augment (bounded_mono W_bound (by decide)) Y_degree.le

theorem J_bound : bounded J 56 :=
  bounded_augment (bounded_mono K_bound (by decide)) N_degree.le

theorem K_rank : finrank ℝ K = 9 := by
  have h : Y ∉ W := above_bound W_bound (by rw [Y_degree]; decide)
  rw [K,rank_augment h,W_rank]

theorem J_rank : finrank ℝ J = 10 := by
  have h : N ∉ K := above_bound K_bound (by rw [N_degree]; decide)
  rw [J,rank_augment h,K_rank]

lemma K_low {p : ℝ[X]} (hp : p ∈ K) (hd : p.natDegree < 44) : p ∈ W :=
  drop_top W_bound (by rw [Y_degree]; decide) hp (by rwa [Y_degree])

lemma J_low {p : ℝ[X]} (hp : p ∈ J) (hd : p.natDegree < 56) : p ∈ K :=
  drop_top K_bound (by rw [N_degree]; decide) hp (by rwa [N_degree])

theorem K_admissible : Admissible K := by
  refine ⟨fun _ h hd => K_low h (by omega),?_⟩
  rintro p ⟨hp,hs⟩
  have hd := fifth_gap hs ((K_bound p hp).trans_lt (by decide))
  exact K_low hp (by omega)

theorem J_admissible : Admissible J := by
  refine ⟨fun _ h hd => K_low (J_low h (by omega)) (by omega),?_⟩
  rintro p ⟨hp,hs⟩
  exact K_admissible.square ⟨J_low hp ((fifth_square_bound _ hs).trans_lt (by decide)),hs⟩

theorem Z_not_in_J : Z ∉ J := by
  intro h
  have hw := K_low (J_low h (by rw [Z_degree]; decide)) (by rw [Z_degree]; decide)
  have := W_bound _ hw
  rw [Z_degree] at this
  contradiction

theorem Z_six : ∃ S, Program initial 6 S ∧ V ≤ S ∧ A ∈ S ∧ Z ∈ S := by
  have hi : (T + (1/2:ℝ) • R)*(T - (1/2:ℝ) • R) = A := by unfold A; algebra
  have p := (program_V P).gate (V.add_mem mem_T (V.smul_mem (1/2:ℝ) mem_R))
    (V.sub_mem mem_T (V.smul_mem (1/2:ℝ) mem_R))
  rw [hi] at p
  have a : A ∈ fifth := new_mem _ _
  exact ⟨_,p.gate a (V_to_fifth mem_H),V_to_fifth.trans le_sup_left,old_mem a,new_mem _ _⟩

theorem K_upper : Shared K 8 :=
  ⟨_,seven.gate (base_seven mem_A) (base_seven mem_G),sup_le_sup_right base_seven _⟩

theorem J_upper : Shared J 9 := by
  obtain ⟨S,hS,hs⟩ := K_upper
  have ht : T ∈ K := old_mem (V_le mem_T)
  have hy : Y ∈ K := new_mem _ _
  exact ⟨_,hS.gate (hs ht) (hs hy),sup_le_sup_right hs _⟩

end

end StructureCompetition.ThreeShared
