module

public import StructureCompetition.ThreeShared.FifthSquare

/-! Two leading differences obstruct the degrees 32 and 48 in the proposed shared continuation. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

theorem H_drop : (H-L^2).natDegree = 6 := by
  rw [H_eq,L_eq,show (X^8 + X^6 + X^3 - (X^4)^2 : ℝ[X]) = X^6 + X^3 by ring]
  compute_degree!

theorem R_drop : (R-L^2).natDegree = 6 := by
  rw [show R-L^2 = H-L^2 + (X^2+X) by unfold R; ring]
  apply (natDegree_add_eq_left_of_natDegree_lt _).trans H_drop
  rw [H_drop]; compute_degree!

theorem mismatch_48 : (extra 2 - A^2).natDegree = 46 := by
  have he : extra 2 - A^2 =
      T^2 * H^2 * (R-L^2) + (L*X^2*T*H^2 + ((1/4:ℝ) • R^2) * (T^2+A)) := by
    unfold extra G A T Prefix.T
    algebra
  have hd : (T^2 * H^2 * (R-L^2)).natDegree = 46 := by
    have hn : R-L^2 ≠ 0 := by
      intro h
      have := R_drop
      rw [h,natDegree_zero] at this
      contradiction
    rw [natDegree_mul (((monic_T P).pow 2).mul ((monic_H P).pow 2)).ne_zero hn,
      ((monic_T P).pow 2).natDegree_mul ((monic_H P).pow 2),natDegree_pow,
      natDegree_pow,degree_T,degree_H,R_drop]
  rw [he]
  apply (natDegree_add_eq_left_of_natDegree_lt _).trans hd
  rw [hd]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  apply max_lt
  · dsimp only [L,T,H,Prefix.T,Prefix.H,Prefix.L,quartic]
    compute_degree!
  · apply lt_of_le_of_lt natDegree_mul_le
    apply lt_of_le_of_lt (Nat.add_le_add (natDegree_smul_le _ _) (natDegree_add_le _ _))
    rw [natDegree_pow,natDegree_pow,R_degree,degree_T,A_degree]
    decide

theorem mismatch_32 : (extra 0 - A*R - (1/4:ℝ) • A).natDegree = 22 := by
  have he : extra 0 - A*R - (1/4:ℝ) • A =
      (1/4:ℝ) • (H^2 * (H-L^2)) + (L*X^2*T +
        (1/4:ℝ) • ((X^2 + X)*(R^2+R*H+H^2)) + (1/16:ℝ) • R^2) := by
    unfold extra G A R T Prefix.T
    rw [pow_zero]
    algebra
  have hd : ((1/4:ℝ) • (H^2*(H-L^2))).natDegree = 22 := by
    have hn : H-L^2 ≠ 0 := by
      intro h
      have := H_drop
      rw [h,natDegree_zero] at this
      contradiction
    rw [natDegree_smul_of_smul_regular _ (IsSMulRegular.of_ne_zero (by norm_num : (1/4:ℝ) ≠ 0)),
      natDegree_mul ((monic_H P).pow 2).ne_zero hn,natDegree_pow,degree_H,H_drop]
  rw [he]
  apply (natDegree_add_eq_left_of_natDegree_lt _).trans hd
  rw [hd]
  dsimp only [L,T,R,H,Prefix.T,Prefix.H,Prefix.L,quartic]
  compute_degree!

theorem first_excluded : extra 0 ∉ fifth*fifth := by
  intro hp
  have ha : A ∈ fifth := new_mem _ _
  have h := (fifth*fifth).sub_mem
    ((fifth*fifth).sub_mem hp (mul_mem_mul ha (V_to_fifth mem_R)))
    ((fifth*fifth).smul_mem (1/4:ℝ) (W_in_square mem_A))
  exact (by decide : ¬(22 ≤ 20)) (mismatch_32 ▸ fifth_floor h (by rw [mismatch_32]; decide))

end

end StructureCompetition.ThreeShared
