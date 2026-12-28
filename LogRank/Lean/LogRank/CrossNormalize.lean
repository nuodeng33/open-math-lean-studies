module

public import LogRank.CrossSingular

/-! Scale the principal pair and its coefficient certificate together. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z]
  {A : Y → Matrix H I ℝ} {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {t : ℝ}


variable {M : Matrix H L ℝ}

structure Principal (M : Matrix H L ℝ) (t : ℝ) where
  level : ℝ
  w : L → ℝ
  large : t < level
  unit : w ⬝ᵥ w = 1
  eigen : (Mᵀ * M) *ᵥ w = level^2 • w
  upper : opLE M level

def principalOf (h : ¬ opLE M t) : Principal M t :=
  Classical.choice (show Nonempty (Principal M t) by
    obtain ⟨σ,w,hs,hw,he,hb⟩ := top_direction h
    exact ⟨⟨σ,w,hs,hw,he,hb⟩⟩)

def Principal.v (P : Principal M t) := P.level⁻¹ • (M *ᵥ P.w)
def Principal.B (P : Principal M t) := P.level⁻¹ • M

theorem Principal.unit_v (P : Principal M t) (ht : 0 < t) : P.v ⬝ᵥ P.v = 1 := by
  have hs : 0 < P.level := ht.trans P.large
  have he : test M P.w = P.level^2 := by
    rw [test_cov,P.eigen,dotProduct_smul,smul_eq_mul,P.unit,mul_one]
  rw [v,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← test,he]
  field_simp

theorem Principal.action (P : Principal M t) : P.B *ᵥ P.w = P.v := by
  rw [B,smul_mulVec,v]

theorem Principal.adjoint (P : Principal M t) (ht : 0 < t) : P.Bᵀ *ᵥ P.v = P.w := by
  have hs : 0 < P.level := ht.trans P.large
  rw [B,v,transpose_smul,smul_mulVec,mulVec_smul,mulVec_mulVec,P.eigen,smul_smul,smul_smul]
  rw [show P.level⁻¹ * P.level⁻¹ * P.level^2 = 1 by field_simp,one_smul]

theorem Principal.short (P : Principal M t) (ht : 0 < t) :
    Contractive P.B := P.upper.normalize (ht.trans P.large)

theorem Principal.price (P : Principal M t) (ht : 0 < t)
    {b : Z → ℝ} (hb : b ⬝ᵥ b ≤ 1) :
    (P.level⁻¹ • b) ⬝ᵥ (P.level⁻¹ • b) ≤ (t⁻¹)^2 := by
  have hs : 0 < P.level := ht.trans P.large
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  have hi : P.level⁻¹ ≤ t⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le ht P.large.le
  exact (mul_le_of_le_one_right (sq_nonneg _) hb).trans
    (pow_le_pow_left₀ (by positivity) hi _)

theorem Principal.lift (P : Principal M t) {b : Z → ℝ}
    (he : flat M = Qᵀ *ᵥ b) : flat P.B = Qᵀ *ᵥ (P.level⁻¹ • b) := by
  rw [mulVec_smul,← he]
  rfl

end LogRank.Moment
