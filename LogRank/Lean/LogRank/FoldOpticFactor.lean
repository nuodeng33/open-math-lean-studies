module

public import LogRank.FoldOpticGuide

/-! Right-hand prices and exact recovery of the unprojected boosted probe. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Matrix Jet Compression Grade Square Square.Fast
open Square.Fast.DoubleMark (boost)
open scoped Classical

variable {Z : Type} [Fintype Z] {h d n W : ℕ} {a : ℕ → ℝ} {c t : ℝ}
    {w : Z → ℕ} {v : Key Z n → ℝ} {H B : Op Z h}

def opticRight (p : h ≤ d) (B : Op Z h) : Matrix (Key Z h) (Key Z d) ℝ :=
  opticScale h • (Sobolev.down Z h * B * (keyPad Z p)ᵀ)

theorem opticRight_cost (p : h ≤ d) (hb : Cost B (t^2)) :
    Cost (opticRight p B) ((opticScale h*t)^2) := by
  intro u
  rw [opticRight,smul_mulVec,en_factor,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← mulVec_mulVec,← mulVec_mulVec]
  exact (Sobolev.down_short _).trans ((hb _).trans
    (mul_le_mul_of_nonneg_left ((keyPad_short Z p).trans u) (sq_nonneg t)))

theorem opticRight_mass (p : h ≤ d) (B : Op Z h) :
    Angle.mass (opticRight p B) ≤ (opticScale h)^2 * Angle.mass B := by
  rw [opticRight,adv_mass_smul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (adv_mass_right (keyPad_short Z p).trans _).trans
    (adv_mass_left Sobolev.down_short _)

theorem optic_factor (p : h ≤ d) (hd : h ≤ n) (ha : ∀ i, 1 ≤ a i) (hc : 1 ≤ c)
    (he : hankel (truncate hd (low w W (attenuate (a ∘ w) v))) * B = H) :
    (optic p hd W ha hc).act w v * opticRight p B =
      boost c (keyPad Z p * H * (keyPad Z p)ᵀ) := by
  rw [optic_act,opticRight,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    inv_mul_cancel₀ (opticScale_pos h).ne',one_smul,← boost_mul]
  unfold paddedCap cap
  rw [Matrix.mul_assoc (keyPad Z p),down_kernel,← he]
  simp only [← Matrix.mul_assoc,Matrix.mul_assoc _ (Sobolev.up Z h) (Sobolev.down Z h),
    Sobolev.left,Matrix.mul_one]

end LogRank.Fold
