module

public import StructureCompetition.ThreeShared.Tower
public import Mathlib.Tactic.Algebra.Basic

/-! Degree gaps in the square span after the only admissible fifth direction. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

abbrev fifth : Reg := augment V A

lemma V_to_fifth : V ≤ fifth := le_sup_left

lemma square_inclusion : V*V ≤ fifth*fifth := by
  intro x hx
  refine Submodule.mul_induction_on hx (fun f hf g hg =>
    mul_mem_mul (V_to_fifth hf) (V_to_fifth hg)) ?_
  exact fun _ _ h k => (fifth*fifth).add_mem h k

lemma old_square : W ≤ V*V := plane_square P A_square G_square

lemma W_in_square : W ≤ fifth*fifth := old_square.trans square_inclusion

lemma fifth_bound : bounded fifth 24 :=
  bounded_augment (bounded_mono (bounded_V P) (by decide)) A_degree.le

lemma fifth_square_bound : bounded (fifth*fifth) 48 :=
  square_bound fifth_bound

lemma A_squared : (A^2).natDegree = 48 := by
  rw [natDegree_pow,A_degree]

theorem fifth_decomposition {p : ℝ[X]} (hp : p ∈ fifth*fifth) :
    ∃ a : ℝ, ∃ v ∈ V, ∃ w ∈ V*V, p = a • (A^2) + (A*v+w) := by
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro x hx y hy
    obtain ⟨f,hf,a,rfl⟩ := mem_augment.mp hx
    obtain ⟨g,hg,b,rfl⟩ := mem_augment.mp hy
    exact ⟨a*b,a • g + b • f,V.add_mem (V.smul_mem a hg) (V.smul_mem b hf),
      f*g,mul_mem_mul hf hg,by algebra⟩
  · intro x y hx hy
    obtain ⟨a,f,hf,g,hg,rfl⟩ := hx
    obtain ⟨b,i,hi,j,hj,rfl⟩ := hy
    exact ⟨a+b,f+i,V.add_mem hf hi,g+j,(V*V).add_mem hg hj,by algebra⟩

lemma middle_bound {v w : ℝ[X]} (hv : v ∈ V) (hw : w ∈ V*V) :
    (A*v+w).natDegree ≤ 36 := by
  have h := square_bound (bounded_V P) _ hw
  have h' := natDegree_mul_le.trans (Nat.add_le_add A_degree.le (bounded_V P _ hv))
  exact (natDegree_add_le _ _).trans (max_le h' (by omega))

theorem fifth_below {p : ℝ[X]} (hp : p ∈ fifth*fifth) (hd : p.natDegree < 48) :
    ∃ v ∈ V, ∃ w ∈ V*V, p = A*v+w := by
  obtain ⟨a,v,hv,w,hw,rfl⟩ := fifth_decomposition hp
  have hl := middle_bound hv hw
  by_cases ha : a = 0
  · exact ⟨v,hv,w,hw,by simp [ha]⟩
  have hu : (a • A^2).natDegree = 48 := by
    rw [natDegree_smul_of_smul_regular _ (IsSMulRegular.of_ne_zero ha),A_squared]
  rw [natDegree_add_eq_left_of_natDegree_lt (hl.trans_lt (by omega))] at hd
  omega

theorem fifth_gap {p : ℝ[X]} (hp : p ∈ fifth*fifth) (hd : p.natDegree < 48) :
    p.natDegree ≤ 36 := by
  obtain ⟨v,hv,w,hw,rfl⟩ := fifth_below hp hd
  exact middle_bound hv hw

theorem fifth_low {p : ℝ[X]} (hp : p ∈ fifth*fifth) (hd : p.natDegree ≤ 24) :
    p ∈ V*V := by
  obtain ⟨v,hv,w,hw,rfl⟩ := fifth_below hp (hd.trans_lt (by decide))
  have hv' : v.natDegree = 0 := by
    by_contra hn
    have hv0 : v ≠ 0 := by rintro rfl; simp at hn
    have hn' : (A*v).natDegree = 24 + v.natDegree := by
      rw [natDegree_mul A_monic.ne_zero hv0,A_degree]
    have hw' : w.natDegree ≤ 24 := square_bound (bounded_V P) _ hw
    rw [natDegree_add_eq_left_of_natDegree_lt (hw'.trans_lt (by omega))] at hd
    omega
  apply (V*V).add_mem _ hw
  rw [eq_C_of_natDegree_eq_zero hv',mul_comm A]
  exact mul_C_mem _ A_square

theorem fifth_floor {p : ℝ[X]} (hp : p ∈ fifth*fifth) (hd : p.natDegree < 24) :
    p.natDegree ≤ 20 := by
  obtain ⟨v,hv,w,hw,eq⟩ := head_below_24 P (fifth_low hp hd.le) hd
  rw [← eq]
  have h := square_bound (bounded_U P) _ hw
  have h' := natDegree_mul_le.trans (Nat.add_le_add (degree_T P).le (bounded_U P _ hv))
  exact (natDegree_add_le _ _).trans (max_le h' (by omega))

end

end StructureCompetition.ThreeShared
