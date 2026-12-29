module

public import LogRank.BlockTiltPairs

/-! Affine unit vectors and their orthogonal coefficient vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockTilt

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real
variable {s t l α β ρ γ : ℝ}

variable [Fintype I]

def point (s : ℝ) (w : I → ℝ) := (√(s+1))⁻¹ • cell (√s) w
def stem (I : Type) (s : ℝ) : Unit ⊕ I → ℝ := cell (√(s+1) / √s) 0
def slope (s : ℝ) (w v : I → ℝ) := (√(s+1)) • cell (-(v ⬝ᵥ w) / √s) v

theorem point_unit (hs : 1 ≤ s) {w : I → ℝ} (hw : w ⬝ᵥ w = 1) :
    point s w ⬝ᵥ point s w = 1 := by
  have h : 0 < s := by linarith
  unfold point
  rw [sq_smul,cell_dot,hw,inv_pow,sq_sqrt (by positivity),mul_self_sqrt h.le]
  field_simp

theorem stem_point (hs : 1 ≤ s) (w : I → ℝ) :
    stem I s ⬝ᵥ point s w = 1 := by
  have h : 0 < s := by linarith
  unfold point stem
  rw [dotProduct_smul,smul_eq_mul,cell_dot,zero_dotProduct,add_zero]
  field_simp

theorem stem_sq (I : Type) [Fintype I] (hs : 1 ≤ s) :
    stem I s ⬝ᵥ stem I s = 1+1/s := by
  have h : 0 < s := by linarith
  unfold stem
  rw [cell_dot,zero_dotProduct,add_zero,← sq,div_pow,
    sq_sqrt (by positivity),sq_sqrt h.le]
  field_simp

theorem slope_point (hs : 1 ≤ s) (w v z : I → ℝ) :
    slope s w v ⬝ᵥ point s z = v ⬝ᵥ (z-w) := by
  have h : 0 < s := by linarith
  unfold slope point
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,cell_dot,dotProduct_sub]
  field_simp
  ring

theorem slope_sq (hs : 1 ≤ s) {w : I → ℝ} (hw : w ⬝ᵥ w = 1) (v : I → ℝ) :
    slope s w v ⬝ᵥ slope s w v ≤ 2*(s+1)*(v ⬝ᵥ v) := by
  have h : 0 < s := by linarith
  have hu := Angle.cs v w
  rw [hw,mul_one] at hu
  unfold slope
  rw [sq_smul,sq_sqrt (by positivity),cell_dot,← sq,div_pow,neg_sq,sq_sqrt h.le]
  have hh := (div_le_iff₀ h).mpr (hu.trans (le_mul_of_one_le_right (Angle.nn v) hs))
  nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ s+1 by positivity)]

end LogRank.BlockTilt
