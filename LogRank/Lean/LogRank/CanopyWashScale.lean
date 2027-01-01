module

public import LogRank.CanopyWashSelect

/-! Rescale both factors within their unit balls and compute the exact gain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyWash

open Finset Real Matrix Compression Moment
open scoped Classical
variable {H J X Y : Type} [Fintype H] [Fintype J]
    {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {y : Y → H → ℝ}
    {A : Matrix J H ℝ} {P B : Matrix H H ℝ} {c δ t : ℝ}

theorem scale_energy (a : ℝ) (v : H → ℝ) : en (a • v) = a^2 * en v := by
  rw [en,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  rfl

theorem fst_unit (hd : 0 < δ) {v : H → ℝ} (h : en v ≤ 1-δ) :
    en ((1+δ/2) • v) ≤ 1 := by
  rw [scale_energy]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
  linarith only [sq_nonneg δ,show 0 ≤ δ^3 by positivity]

theorem snd_unit (hd : δ ≤ 1/4) {v : H → ℝ} (h : en v ≤ 1+δ/2) :
    en ((1-δ/4) • v) ≤ 1 := by
  rw [scale_energy]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
  linarith only [sq_nonneg δ,mul_le_mul_of_nonneg_right hd (sq_nonneg δ)]

theorem gain (hd : 0 < δ) (he : δ ≤ 1/4) :
    1+δ/5 ≤ (1+δ/2)*(1-δ/4) := by
  linarith only [hd,mul_le_mul_of_nonneg_right he hd.le]

theorem Whitening.column (h : Whitening U x (δ/(2*c^2)) P B)
    (hu : U.Nonempty) (hc : 0 < c) (hd : 0 < δ) {v : H → ℝ} (hv : en v ≤ 1)
    (hp : ∀ i ∈ U, |x i ⬝ᵥ v| ≤ c) :
    en (B *ᵥ v) ≤ 1+δ/2 := by
  rw [h.right]
  refine add_le_add hv ((mul_le_mul_of_nonneg_left (avg_le hu ?_)
    (by positivity : (0:ℝ) ≤ δ/(2*c^2))).trans_eq
    (show δ/(2*c^2)*c^2 = δ/2 by field_simp))
  intro i hi
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp i hi) 2

theorem Whitening.factor (h : Whitening U x t P B) (u v : H → ℝ) (δ : ℝ) :
    ((1+δ/2) • P *ᵥ u) ⬝ᵥ ((1-δ/4) • B *ᵥ v) = (1+δ/2)*(1-δ/4)*(u ⬝ᵥ v) := by
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,h.forward,mul_assoc]

theorem fit_mass (hc : 0 < c) (hm : 4*c^2*Angle.mass A ≤ δ^2) :
    Angle.mass A ≤ δ/(2*c^2)*(δ/2) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*c^2)
  refine hm.trans_eq ?_
  field_simp
  ring

end LogRank.CanopyWash
