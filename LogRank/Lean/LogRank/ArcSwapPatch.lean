module

public import LogRank.ArcSwapWalk
public import LogRank.ArcBridgePatch

/-! Factor a corrected mark through one old mark and a pair of old marks
at the same enlarged filter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Swap

open Equiv Finset Real Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z U V : Type} [Fintype Z] [Fintype U] [Fintype V] {d k h n m s : ℕ}
    {H G J : Op Z d} {f : Coef Z d} {r t u a b C X : ℝ}

variable {B : Bi Z d}

theorem patch_rate (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J)
    (gJ : J*J = J) (hg : G*J = G) (H : Op Z d) :
    Rate (fun u => H * patch G J u) := by
  intro u t ht htu
  have ht' := zero_lt_one.trans_le ht
  have hu : 1 ≤ u/t := (one_le_div ht').mpr htu
  refine ⟨(patch G J (u/t))ᵀ,?_,?_⟩
  · simpa only [max_eq_right hu] using
      patch_rate_cost (zero_le_one.trans hu) hG gG hJ gJ hg
  rw [transpose_transpose,Matrix.mul_assoc,patch_compose gG gJ hg (nested_rev hG hJ hg),
    mul_div_cancel₀ _ ht'.ne']

theorem patch_inverse (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J)
    (gJ : J*J = J) (hg : G*J = G) (hu : 1 ≤ u) :
    patch G J u * patch G J u⁻¹ = J := by
  rw [patch_compose gG gJ hg (nested_rev hG hJ hg),
    mul_inv_cancel₀ (zero_lt_one.trans_le hu).ne',patch,one_smul]
  abel

theorem inverse_cost (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J)
    (gJ : J*J = J) (hg : G*J = G) (hu : 1 ≤ u) :
    Cost (patch G J u⁻¹)ᵀ 1 := by
  have ht : 0 ≤ u⁻¹ := inv_nonneg.mpr (zero_le_one.trans hu)
  simpa only [max_eq_left (inv_le_one_of_one_le₀ hu),one_pow] using patch_rate_cost ht hG gG hJ gJ hg

omit [Fintype V] in
theorem binary_move (M : Rect Z d U) (R : Matrix U V ℝ) :
    binary M * kronecker R R = binary (M*R) := by
  rw [binary,Matrix.mul_assoc,GateProof.kron_comp]
  rfl

private theorem kept (hG : Gᵀ = G) (hJ : Jᵀ = J) (gJ : J*J = J)
    (hg : G*J = G) (he : J*B=J*B*kronecker J J) (u : ℝ) :
    kronecker J J * (Bᵀ * patch G J u) = Bᵀ * patch G J u := by
  have h₁ : J * patch G J u = patch G J u :=
    GateProof.patch_left (nested_rev hG hJ hg) gJ u
  have h₂ : kronecker J J * (J*B)ᵀ = (J*B)ᵀ := by
    have hv := congrArg Matrix.transpose he.symm
    rw [transpose_mul,show (kronecker J J)ᵀ = kronecker Jᵀ Jᵀ from rfl,hJ] at hv
    exact hv
  have h₃ : (J*B)ᵀ * patch G J u = Bᵀ * patch G J u := by
    rw [transpose_mul,hJ,Matrix.mul_assoc,h₁]
  rw [← h₃,← Matrix.mul_assoc,h₂]

theorem single_step (hG : Gᵀ = G) (gG : G*G = G) (hJ : Jᵀ = J)
    (gJ : J*J = J) (hg : G*J = G) (he : J*B=J*B*kronecker J J)
    (hc : Cost B 16) (hu : 1 ≤ u) :
    Step (stem Z d * patch G J u) (bent B * patch G J u) u := by
  let P := patch G J u
  let T := patch G J u⁻¹
  have hP : Cost Pᵀ (u^2) := by
    simpa only [max_eq_right hu] using patch_rate_cost (zero_le_one.trans hu) hG gG hJ gJ hg
  have hT : Cost Tᵀ 1 := inverse_cost hG gG hJ gJ hg hu
  have hp : P*T=J := patch_inverse hG gG hJ gJ hg hu
  let W := Pᵀ * B * kronecker Tᵀ Tᵀ
  have hw : Cost W (16*u^2) := by
    simpa only [one_mul,mul_one,mul_comm (u^2) (16:ℝ)] using
      (hP.comp hc (sq_nonneg _)).comp (hT.kron hT zero_le_one) (by positivity)
  refine ⟨1,(1/2:ℝ) • W,?_,?_,?_⟩
  · intro x
    simp
  · intro x
    rw [smul_mulVec,en_factor]
    exact (mul_le_of_le_one_left (en_nn _) (by norm_num)).trans (hw _)
  have hq : binary (stem Z d * P) * Wᵀ = forked Z d * (Bᵀ * P) := by
    unfold W
    rw [transpose_mul,transpose_mul,transpose_transpose,
      show (kronecker Tᵀ Tᵀ)ᵀ = kronecker T T by
        rw [show (kronecker Tᵀ Tᵀ)ᵀ = kronecker Tᵀᵀ Tᵀᵀ from rfl,transpose_transpose],
      ← Matrix.mul_assoc,binary_move,Matrix.mul_assoc (stem Z d),hp]
    rw [binary,← GateProof.kron_comp,← Matrix.mul_assoc (cut Z d)ᵀ,← forked,
      Matrix.mul_assoc (forked Z d),kept hG hJ gJ hg he]
  rw [transpose_one,Matrix.mul_one,transpose_smul,Matrix.mul_smul,hq,bent,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc (forked Z d),sub_add_cancel]

end LogRank.Square.Fast.Arc.Swap
