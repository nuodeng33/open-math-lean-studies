module

public import LogRank.ArcBridgePatch

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d : ℕ} {G J : Op Z d} {v t : ℝ}

omit [Fintype Z] in
theorem bridge_difference (G J : Op Z d) (t : ℝ) :
    kronecker (patch G J t) (patch G J t) - kronecker G G =
      t • (kronecker (J-G) (patch G J t) + kronecker G (J-G)) := by
  ext ⟨i,j⟩ ⟨a,b⟩
  simp only [patch,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.smul_apply,
    Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
  ring

theorem bridge_difference_cost (ht : 0 ≤ t) (ht' : t ≤ 1) (hG : Gᵀ = G)
    (gG : G*G = G) (hJ : Jᵀ = J) (gJ : J*J = J) (hg : G*J = G) :
    Cost (kronecker (patch G J t) (patch G J t) - kronecker G G) (10*t^2) := by
  have hm : Moment.Contractive (J-G) :=
    proj_contractive (by rw [transpose_sub,hJ,hG])
      (nested_diff gG gJ hg (nested_rev hG hJ hg))
  have hx := proj_contractive hG gG
  have hy := proj_contractive hJ gJ
  have hc := GateProof.patch_cost hx hy ht ht'
  have ha := (cost_one hm).kron hc zero_le_one
  have hb := (cost_one hx).kron (cost_one hm) zero_le_one
  intro x
  rw [bridge_difference,smul_mulVec,add_mulVec,en_factor,mul_comm (10:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (en_add _ _).trans
  linarith only [ha x,hb x]

theorem bridge_weight_cost (hv : 1 ≤ v) (hG : Gᵀ = G) (gG : G*G = G)
    (hJ : Jᵀ = J) (gJ : J*J = J) (hg : G*J = G) :
    Cost (bridgeWeight G J v) ((16/v)^2) := by
  have hv' := zero_lt_one.trans_le hv
  have hm := bridge_difference_cost (inv_nonneg.mpr hv'.le)
    (inv_le_one_of_one_le₀ hv) hG gG hJ gJ hg
  have hh := ((cost_one (proj_contractive hG gG)).comp (GateProof.link_cost Z d)
    zero_le_one).comp hm (by norm_num)
  intro x
  rw [bridgeWeight,smul_mulVec,en_factor]
  apply (mul_le_mul_of_nonneg_left (hh x) (sq_nonneg _)).trans
  rw [← mul_assoc,div_eq_mul_inv (16:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (en_nn x)
  rw [mul_pow]
  nlinarith only [sq_nonneg v⁻¹]

end LogRank.Square.Fast.Arc
