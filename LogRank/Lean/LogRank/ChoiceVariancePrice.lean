module

public import LogRank.SlotMixFamily

/-! The two Frobenius estimates each contribute the same squared mass.
The dimension of a basis cancels before taking the square root. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceVariance

open Matrix Angle SlotVariance
open scoped Classical Kronecker

variable {I T D : Type} [Fintype I] [DecidableEq I] {M : ℝ}

private theorem gram_bound (V R : Matrix I I ℝ)
    (hV : (M • (1 : Matrix I I ℝ) - Vᵀ * V).PosSemidef) :
    mass (Vᵀ * V * R) ≤ M^2 * mass R := by
  have hlim : PairBand.limit (Vᵀ * V) M := by
    intro v
    have hv := (posSemidef_iff_dotProduct_mulVec.mp hV).2 v
    rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul] at hv
    exact sub_nonneg.mp hv
  exact JointPick.mass_mul (hlim.op (transpose_pos V)) R

variable [Fintype T] [Nonempty T] [Fintype D] [Nonempty D]
  {a : T → D → D → ℝ}

theorem price (ha : SlotMix.Family a) (V : T × D → Matrix I I ℝ) (R : Matrix I I ℝ)
    (hM : 0 ≤ M) (hV : ∀ z, (M • (1 : Matrix I I ℝ) - (V z)ᵀ * V z).PosSemidef) :
    nuclear (meanMat (fun z => centered a z ⊗ₖ ((V z * R)ᵀ * (V z * R)))) ≤
      (M / Real.sqrt (Fintype.card T : ℝ)) * mass R := by
  have hr := mass_nn R
  have hleft : mass ((1 : Matrix D D ℝ) ⊗ₖ Rᵀ) = (Fintype.card D : ℝ) * mass R := by
    rw [mass,kron_inner,transpose_one,Matrix.one_mul,trace_one]
    exact congrArg (fun u => (Fintype.card D : ℝ)*u) (mass_trans R)
  have hright := SlotVariance.bound a (fun z => (V z)ᵀ * V z * R) ha.basis ha.unbiased
    (fun z => gram_bound (V z) R (hV z))
  rw [mean_gram_factor]
  apply le_of_sq_le_sq _ (by positivity)
  refine (nuclear_charge _ _).trans ?_
  rw [hleft,mul_pow,div_pow,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left hright (by positivity)).trans_eq ?_
  field_simp

end LogRank.ChoiceVariance
