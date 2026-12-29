module

public import LogRank.SlotVariance
public import LogRank.PairBandGram

/-! Nuclear norm of a centered average of Gram matrices with a common right factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotVariance

open Finset Matrix Angle
open scoped Classical Kronecker

variable {T D I : Type} {M : ℝ} [Fintype I]

theorem gram_mass [DecidableEq I] (V R : Matrix I I ℝ)
    (hr : mass R = 1) (hV : (M • (1 : Matrix I I ℝ) - Vᵀ * V).PosSemidef) :
    mass (Vᵀ * V * R) ≤ M^2 := by
  have hlim : PairBand.limit (Vᵀ * V) M := by
    intro v
    have hv := (posSemidef_iff_dotProduct_mulVec.mp hV).2 v
    rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul] at hv
    exact sub_nonneg.mp hv
  have hp : (Vᵀ * V).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self V
  simpa only [hr,mul_one] using JointPick.mass_mul (hlim.op hp) R

variable [Fintype T] [Fintype D]

theorem mean_gram_factor (a : T → D → D → ℝ) (V : T × D → Matrix I I ℝ)
    (R : Matrix I I ℝ) :
    meanMat (fun z => centered a z ⊗ₖ ((V z * R)ᵀ * (V z * R))) =
      ((1 : Matrix D D ℝ) ⊗ₖ Rᵀ) *
        meanMat (fun z => centered a z ⊗ₖ ((V z)ᵀ * V z * R)) := by
  rw [meanMat_eq,meanMat_eq,Matrix.mul_smul,Matrix.mul_sum]
  simp only [← mul_kronecker_mul,Matrix.one_mul,transpose_mul,Matrix.mul_assoc]

/-- The factor from the dimension in the Frobenius estimate cancels against
the mass of the identity in the common left factor. -/
theorem price [Nonempty T] [Nonempty D] [DecidableEq I]
    (a : T → D → D → ℝ) (V : T × D → Matrix I I ℝ) (R : Matrix I I ℝ)
    (ha : ∀ p i j, a p i ⬝ᵥ a p j = if i = j then 1 else 0)
    (hu : ∀ p q, p ≠ q → ∀ i j, (a p i ⬝ᵥ a q j)^2 = 1 / (Fintype.card D : ℝ))
    (hr : mass R = 1) (hM : 0 ≤ M)
    (hV : ∀ z, (M • (1 : Matrix I I ℝ) - (V z)ᵀ * V z).PosSemidef) :
    nuclear (meanMat (fun z => centered a z ⊗ₖ ((V z * R)ᵀ * (V z * R)))) ≤
      M / Real.sqrt (Fintype.card T : ℝ) := by
  have hleft : mass ((1 : Matrix D D ℝ) ⊗ₖ Rᵀ) = (Fintype.card D : ℝ) := by
    rw [mass,kron_inner,transpose_one,Matrix.one_mul,trace_one]
    change _ * mass Rᵀ = _
    rw [mass_trans,hr,mul_one]
  have hright := bound a (fun z => (V z)ᵀ * V z * R) ha hu
    (fun z => gram_mass (V z) R hr (hV z))
  rw [mean_gram_factor]
  apply le_of_sq_le_sq _ (by positivity)
  refine (nuclear_charge _ _).trans ?_
  rw [hleft,div_pow,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left hright (Nat.cast_nonneg _)).trans_eq ?_
  field_simp

end LogRank.SlotVariance
