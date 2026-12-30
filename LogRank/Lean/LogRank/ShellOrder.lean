module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! Monotonicity of positive square roots of real matrices, including singular roots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {R S : Matrix I I ℝ}

/-- Compare the roots by testing the difference of the squares on
each eigenvector of the difference of the roots. -/
theorem sqrt_order (hr : R.PosSemidef) (hs : S.PosSemidef)
    (h : (S * S - R * R).PosSemidef) : (S - R).PosSemidef := by
  have hd := hs.isHermitian.sub hr.isHermitian
  apply hd.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  change 0 ≤ hd.eigenvalues i
  let v : I → ℝ := hd.eigenvectorBasis i
  have he : (S - R) *ᵥ v = hd.eigenvalues i • v := hd.mulVec_eigenvectorBasis i
  have hv : hd.eigenvalues i = v ⬝ᵥ (S *ᵥ v) - v ⬝ᵥ (R *ᵥ v) := by
    simpa only [star_trivial,sub_mulVec,dotProduct_sub,RCLike.re_to_real,v]
      using hd.eigenvalues_eq i
  have hsym : (S - R)ᵀ = S - R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hd.eq
  have ht := dotProduct_transpose_mulVec (S - R) (S *ᵥ v) v
  rw [hsym,he,dotProduct_smul,smul_eq_mul,dotProduct_comm (S *ᵥ v)] at ht
  have hp := h.dotProduct_mulVec_nonneg v
  have hdiff : S * S - R * R = (S - R) * S + R * (S - R) := by
    rw [sub_mul,mul_sub,sub_add_sub_cancel]
  rw [star_trivial,hdiff,add_mulVec,dotProduct_add,← mulVec_mulVec,
    ← mulVec_mulVec,← ht,he,mulVec_smul,dotProduct_smul,smul_eq_mul,← mul_add] at hp
  have h₀ := hs.dotProduct_mulVec_nonneg v
  rw [star_trivial] at h₀
  by_contra! hn
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos hn (by linarith only [hv,h₀,hn]))

end LogRank.Shell
