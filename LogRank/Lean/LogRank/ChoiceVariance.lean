module

public import LogRank.ChoiceVariancePerturb
public import LogRank.ChoiceVariancePrice

/-! Small relative smoothing error and preservation of mean trace
suffice for the centered covariance estimate, including at zero trace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceVariance

open Matrix Angle PairLaw SlotVariance SlotEntropy
open scoped Classical Kronecker

variable {T D I X : Type} [Fintype T] [Nonempty T] [Fintype D] [Nonempty D]
  [Fintype I] [Fintype X] {a : T → D → D → ℝ} {M : ℝ}
  {α : Matrix X I ℝ} {β : T × D → Matrix X I ℝ}

theorem small (ha : SlotMix.Family a) (hM : 0 < M)
    (hs : M / Real.sqrt (Fintype.card T : ℝ) ≤ 1/8)
    (hm : mean (fun z => (density (β z)).trace) = (density α).trace)
    (he : SlotSmooth.error M α β ≤ (density α).trace / 16384) :
    nuclear (meanMat (fun z => centered a z ⊗ₖ density (β z))) ≤
      (density α).trace / 4 := by
  let R := (spectrum α).rt
  let W (z : T × D) := (spectrum (β z)).rt
  let V (z : T × D) := SlotSmooth.smooth (spectrum (β z)) (spectrum α) M
  have hr : mass R = (density α).trace := (spectrum α).rt_mass
  have hw : mean (fun z => mass (W z)) = (density α).trace := by
    simpa only [W,StatePick.View.rt_mass] using hm
  have hf (z : T × D) : (W z)ᵀ * W z = density (β z) := by
    unfold W
    rw [StatePick.View.rt_symm,StatePick.View.rt_sq]
  have h₁ := perturb ha W (fun z => V z * R) (by rw [hw]; exact he)
  have h₂ := (price ha V R hM.le (fun _ => SlotSmooth.smooth_control _ _ hM)).trans
    (mul_le_mul_of_nonneg_right hs (mass_nn R))
  rw [hr] at h₂
  simp only [hw,hf] at h₁
  let B := meanMat (fun z => centered a z ⊗ₖ ((V z * R)ᵀ * (V z * R)))
  have ht := nuclear_add (meanMat (fun z => centered a z ⊗ₖ density (β z)) - B) B
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add h₁ h₂).trans_eq (by ring))

end LogRank.ChoiceVariance
