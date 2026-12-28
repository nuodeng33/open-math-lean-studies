module

public import LogRank.BandsPulse

/-! Uniform lower bound for the selected entry of the first filter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


theorem gram_major (i : ℕ) (l : A → ℕ) (a : A) :
    let H := hankel (witness i l)
    H *ᵥ (Hᵀ *ᵥ Pi.single (major a) 1) = scale i • pulse i l a := by
  dsimp only
  have hr : (hankel (witness i l))ᵀ *ᵥ Pi.single (major a) 1 =
      scale i • Pi.single (midKey a) 1 := by
    rw [mulVec_single_one]
    funext w
    simp only [col_apply,transpose_apply,major,major_row,Pi.smul_apply,midKey,
      smul_eq_mul,Pi.single_apply]
  rw [hr,mulVec_smul,mulVec_single_one]
  rfl

theorem reverse_action {H P : Matrix I I ℝ} {t : ℝ} (hp : Shrink H t P) (x : I → ℝ) :
    H *ᵥ (Hᵀ *ᵥ x) - P *ᵥ (H *ᵥ (Hᵀ *ᵥ x)) = t • (P *ᵥ x) := by
  have hv := congrArg (fun M : Matrix I I ℝ => M *ᵥ x) (shrink_reverse hp)
  rwa [← mulVec_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,smul_mulVec] at hv

theorem entry_formula (i : ℕ) (l : A → ℕ) (a : A) :
    (reg i + level i (l a)) * stage (witness i l) i (minor a) (major a) =
      scale i * scale (i+l a) := by
  have hp := stage_shrink (witness i l) i
  have hx := Gap.shrink_column hp (minor a) _ (pulse_eigen i l a)
  have hv := reverse_action hp (Pi.single (major a) 1)
  rw [gram_major,mulVec_smul,mulVec_single_one] at hv
  have he := congrFun hv (minor a)
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,col_apply,pulse_minor] at he
  rw [pulse_minor] at hx
  apply mul_left_cancel₀ (reg_pos i).ne'
  linear_combination
    -(reg i + level i (l a)) * he + -(scale i) * hx

theorem entry_lower (i : ℕ) (l : A → ℕ) (a : A) :
    (amp (l a))⁻¹ / 8 ≤ stage (witness i l) i (minor a) (major a) := by
  have h₁ := scale_pos i
  have h₂ := scale_pos (i+l a)
  have ht := scale_le i (l a)
  have he : reg i + level i (l a) ≤ 8 * scale i ^ 2 := by
    rw [level]
    nlinarith only [scale_sq i,h₁,h₂,ht]
  have hc : 0 < reg i + level i (l a) := by
    have hh := reg_pos i
    unfold level
    positivity
  apply le_of_mul_le_mul_left _ hc
  rw [entry_formula,scale_next]
  exact (mul_le_mul_of_nonneg_right he
    (div_nonneg (inv_nonneg.mpr (amp_pos _).le) (by norm_num))).trans_eq (by ring)

end LogRank.Bands
