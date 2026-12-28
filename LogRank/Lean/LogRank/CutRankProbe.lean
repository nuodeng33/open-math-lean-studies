module

public import LogRank.CutRankRight

/-! Compression of a covariance frame after projecting the later test onto its
witness span. This keeps the original contraction threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Matrix Moment Finset
variable {H I J K L Z : Type} [Fintype H] [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype Z] {m n r : ℕ}

theorem cut_rank_mass {A : Matrix H I ℝ} {B : Matrix H J ℝ} {T : Matrix H K ℝ}
    (hg : A * Aᵀ = B * Bᵀ + T * Tᵀ) (D : Matrix Z H ℝ) :
    Angle.mass (D*A) = Angle.mass (D*B) + Angle.mass (D*T) := by
  have he {W : Type} [Fintype W] (R : Matrix H W ℝ) :
      Angle.mass (D*R) = (D*(R*Rᵀ)*Dᵀ).trace := by
    rw [Angle.mass,transpose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc]
  rw [he,he,he,hg,Matrix.mul_add,Matrix.add_mul,trace_add]

theorem cut_rank_probe {A : Matrix H I ℝ} {B : Matrix H J ℝ} {T : Matrix H K ℝ}
    (hg : A * Aᵀ = B * Bᵀ + T * Tᵀ) (Q : Matrix Z (H × L) ℝ) (w : L → ℝ) :
    probe Q A w = probe Q B w + probe Q T w := by
  simp only [probe_mass,cut_rank_mass hg]

omit [Fintype H] [Fintype Z] in
theorem cut_rank_section (Q : Matrix K (H × L) ℝ) (D : Matrix Z K ℝ) (w : L → ℝ) :
    sectionAt (D * Q) w = D * sectionAt Q w := by
  ext z h
  simp only [sectionAt,of_apply,Matrix.mul_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem cut_rank_estimate {A : Matrix H I ℝ} {B : Matrix H J ℝ} {T : Matrix H I ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hg : A * Aᵀ = B * Bᵀ + T * Tᵀ)
    (hT : Square.Cost T δ) {Q : Matrix K (H × L) ℝ} {D : Matrix Z K ℝ}
    (hQ : Contractive Q) (hD : Contractive D) {w : L → ℝ} (hw : w ⬝ᵥ w = 1) :
    probe (D*Q) A w ≤ probe Q B w + δ * Angle.mass D := by
  rw [cut_rank_probe hg]
  apply add_le_add
  · rw [probe_mass,probe_mass,cut_rank_section,Matrix.mul_assoc]
    exact adv_mass_left hD _
  rw [probe_mass,cut_rank_section]
  exact (hT.right_mul hδ _).trans
    (mul_le_mul_of_nonneg_left (adv_mass_right (hQ.sectionAt hw) D) hδ)

def cutWidth (r n : ℕ) : ℕ := 2 * (r+1) * n^64

def cutScale (n : ℕ) : ℝ := 2 * (n:ℝ)^32

theorem cut_width_pos (r : ℕ) (hn : 0 < n) : 0 < cutWidth r n := by
  unfold cutWidth
  positivity

theorem cut_scale_pos (hn : 0 < n) : 0 < cutScale n := by
  unfold cutScale
  positivity

theorem cut_rank_charge (r : ℕ) (hn : 0 < n) :
    ((cutScale n)^2)⁻¹ + (cutWidth r n:ℝ)⁻¹ * (r:ℝ) ≤ ((n:ℝ)^64)⁻¹ := by
  have hp : 0 < (n:ℝ)^64 := by positivity
  rw [cutScale,mul_pow,← pow_mul,show (32:ℕ)*2 = 64 by norm_num,cutWidth]
  push_cast
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) r]

theorem cut_rank_bound {A : Matrix H I ℝ} {B : Matrix H (Fin (cutWidth r n)) ℝ}
    {T : Matrix H I ℝ} (hn : 0 < n)
    (hg : A * Aᵀ = B * Bᵀ + T * Tᵀ)
    (hT : Square.Cost T (cutWidth r n:ℝ)⁻¹) {Q : Matrix K (H × L) ℝ} {D : Matrix Z K ℝ}
    (hQ : Contractive Q) (hD : Contractive D) (hd : Angle.mass D ≤ r)
    {w : L → ℝ} (hw : w ⬝ᵥ w = 1) (hp : probe Q B w ≤ ((cutScale n)^2)⁻¹) :
    probe (D*Q) A w ≤ ((n:ℝ)^64)⁻¹ := by
  apply (cut_rank_estimate (by positivity) hg hT hQ hD hw).trans
  exact (add_le_add hp (mul_le_mul_of_nonneg_left hd (by positivity))).trans
    (cut_rank_charge r hn)

end LogRank.Jet
