module

public import LogRank.SlotMixFamily

/-! The perturbation bound is homogeneous in the mean squared mass.
Neither a unit row assumption nor division by the mass is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceVariance

open Matrix Angle PairLaw SlotVariance
open scoped Classical Kronecker

variable {I T D : Type} [Fintype I]

private theorem gram_diff (U Z : Matrix I I ℝ) :
    nuclear (Uᵀ * U - Zᵀ * Z) ≤ mass U / 32 + 33 * mass (U-Z) := by
  let W := U - Z
  have hw := mass_nn W
  have hu := mass_nn U
  have cross {x : ℝ} (h : x^2 ≤ mass U * mass W) :
      x ≤ mass U / 64 + 16 * mass W := by
    apply le_of_sq_le_sq _ (by positivity)
    exact h.trans (by nlinarith only [sq_nonneg (mass U / 64 - 16 * mass W)])
  have h₁ : nuclear (Uᵀ * W) ≤ mass U / 64 + 16 * mass W := by
    apply cross
    simpa only [mass_trans] using nuclear_charge Uᵀ W
  have h₂ : nuclear (Wᵀ * U) ≤ mass U / 64 + 16 * mass W := by
    apply cross
    simpa only [mass_trans,mul_comm] using nuclear_charge Wᵀ U
  have h₃ : nuclear (Wᵀ * (-W)) ≤ mass W := by
    apply le_of_sq_le_sq _ hw
    have hn : mass (-W) = mass W := by simp [mass_sum]
    simpa only [mass_trans,hn,sq] using nuclear_charge Wᵀ (-W)
  have he : Uᵀ * U - Zᵀ * Z = Uᵀ * W + Wᵀ * U + Wᵀ * (-W) := by
    unfold W
    rw [transpose_sub,Matrix.mul_neg,Matrix.sub_mul,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.mul_sub]
    abel
  rw [he]
  refine (nuclear_add _ _).trans
    ((add_le_add ((nuclear_add _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq ?_)
  unfold W
  ring

variable [Fintype D] [Nonempty D] {a : T → D → D → ℝ}

private theorem local_bound (ha : SlotMix.Family a) (z : T × D) (U Z : Matrix I I ℝ) :
    nuclear (centered a z ⊗ₖ (Uᵀ * U - Zᵀ * Z)) ≤ mass U / 16 + 66 * mass (U-Z) := by
  refine (SlotFidelity.nuclear_tensor_le _ _).trans
    ((mul_le_mul (SlotPerturb.centered_le a ha.unit z)
      (gram_diff U Z) (nuclear_nn _) (by norm_num)).trans_eq ?_)
  ring

theorem perturb [Fintype T] (ha : SlotMix.Family a)
    (U Z : T × D → Matrix I I ℝ)
    (he : mean (fun z => mass (U z - Z z)) ≤ mean (fun z => mass (U z)) / 16384) :
    nuclear (meanMat (fun z => centered a z ⊗ₖ ((U z)ᵀ * U z)) -
      meanMat (fun z => centered a z ⊗ₖ ((Z z)ᵀ * Z z))) ≤
        mean (fun z => mass (U z)) / 8 := by
  have eq : meanMat (fun z => centered a z ⊗ₖ ((U z)ᵀ * U z)) -
      meanMat (fun z => centered a z ⊗ₖ ((Z z)ᵀ * Z z)) =
      meanMat (fun z => centered a z ⊗ₖ ((U z)ᵀ * U z - (Z z)ᵀ * Z z)) := by
    ext i j
    simp only [meanMat,Matrix.of_apply,Matrix.kroneckerMap_apply,Matrix.sub_apply,
      mul_sub,PairLaw.diff]
  have hn := PairLaw.nn_of fun z => mass_nn (U z)
  rw [eq]
  apply (SlotPerturb.nuclear_mean _).trans
  apply (PairLaw.mono (fun z => local_bound ha z (U z) (Z z))).trans
  rw [PairLaw.plus,PairLaw.times]
  simp only [div_eq_mul_inv,PairLaw.times']
  linarith only [he,hn]

end LogRank.ChoiceVariance
