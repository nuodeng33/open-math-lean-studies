module

public import LogRank.SlotVariance
public import LogRank.SlotFidelityTensor
public import LogRank.SlotFidelityTrace
public import LogRank.TwistExpansion

/-! A Frobenius approximation of the factors gives a nuclear norm
approximation of the centered tensor average. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotPerturb

open Finset Matrix Angle SlotVariance SlotFidelity PairLaw
open scoped Classical Kronecker

variable {T D I Z : Type} [Fintype I] [Fintype Z] [Fintype D] [Nonempty D]

theorem nuclear_mean (A : Z → Matrix I I ℝ) :
    nuclear (meanMat A) ≤ mean (fun z => nuclear (A z)) := by
  obtain ⟨U,hu,he⟩ := polar_test_exists (meanMat A)
  rw [← he,meanMat_eq,Matrix.smul_mul,Matrix.sum_mul,trace_smul,trace_sum,smul_eq_mul,
    as_sum,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => hu.bound (A z)) (by positivity)

theorem nuclear_sub (A B : Matrix I I ℝ) :
    nuclear (A-B) ≤ nuclear A + nuclear B := by
  obtain ⟨U,hu,he⟩ := polar_test_exists (A-B)
  have hn : PolarTest (-U) := by
    intro J _ W
    rw [Matrix.mul_neg,show mass (-(W*U)) = mass (W*U) by simp [mass_sum]]
    exact hu W
  have h := hn.bound B
  rw [transpose_neg,Matrix.mul_neg,trace_neg] at h
  rw [← he,Matrix.sub_mul,trace_sub,sub_eq_add_neg]
  exact add_le_add (hu.bound A) h

theorem centered_le (a : T → D → D → ℝ) (ha : ∀ p i, a p i ⬝ᵥ a p i = 1) (z : T × D) :
    nuclear (centered a z) ≤ 2 := by
  have hh (v : D → ℝ) : (vecMulVec v v).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star v
  have hi : ((Fintype.card D : ℝ)⁻¹ • (1 : Matrix D D ℝ)).PosSemidef :=
    PosSemidef.one.smul (by positivity)
  unfold SlotVariance.centered
  apply (nuclear_sub _ _).trans
  rw [nuclear_psd (hh _),nuclear_psd hi,trace_vecMulVec,ha,trace_smul,smul_eq_mul,
    trace_one,inv_mul_cancel₀ (by positivity)]
  norm_num

theorem local_bound (a : T → D → D → ℝ) (ha : ∀ p i, a p i ⬝ᵥ a p i = 1)
    (z : T × D) (X Y : Matrix I I ℝ) (hx : mass X = 1) :
    nuclear (centered a z ⊗ₖ (Xᵀ * X - Yᵀ * Y)) ≤ 1/16 + 130 * mass (X-Y) := by
  refine (nuclear_tensor_le _ _).trans ((mul_le_mul (centered_le a ha z)
    (nuclear_gr_diff X Y hx) (nuclear_nn _) (by norm_num)).trans ?_)
  have h := sq_nonneg (Real.sqrt (mass (X-Y)) - 1/64)
  rw [sub_sq,Real.sq_sqrt (mass_nn _)] at h
  linarith only [h]

theorem bound [Fintype T] [Nonempty T] (a : T → D → D → ℝ)
    (X Y : T × D → Matrix I I ℝ) (ha : ∀ p i, a p i ⬝ᵥ a p i = 1)
    (hx : ∀ z, Angle.mass (X z) = 1)
    (he : PairLaw.mean (fun z => Angle.mass (X z - Y z)) ≤ 1/16384) :
    Angle.nuclear (meanMat (fun z => centered a z ⊗ₖ ((X z)ᵀ * X z)) -
      meanMat (fun z => centered a z ⊗ₖ ((Y z)ᵀ * Y z))) ≤ 1/8 := by
  have eq : meanMat (fun z => centered a z ⊗ₖ ((X z)ᵀ * X z)) -
      meanMat (fun z => centered a z ⊗ₖ ((Y z)ᵀ * Y z)) =
      meanMat (fun z => centered a z ⊗ₖ ((X z)ᵀ * X z - (Y z)ᵀ * Y z)) := by
    ext i j
    simp only [meanMat,Matrix.of_apply,Matrix.kroneckerMap_apply,Matrix.sub_apply,
      mul_sub,PairLaw.diff]
  rw [eq]
  apply (nuclear_mean _).trans
  apply (PairLaw.mono (fun z => local_bound a ha z (X z) (Y z) (hx z))).trans
  rw [PairLaw.plus,PairLaw.const,PairLaw.times]
  linarith only [he]

end LogRank.SlotPerturb
