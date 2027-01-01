module

public import LogRank.EquinoxMeasure
public import LogRank.GroveTail

/-! All linear observations have identical second moments. Each member has the same mean squared correlation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


open Moment
variable [Fintype H] [Fintype J] {x : X → H → ℝ} {y : Y → H → ℝ}

theorem Aligned.axis (h : Aligned f U T x y) (v : H → ℝ) :
    Moment.avg U (fun i => (x i ⬝ᵥ v)^2) = Moment.avg T (fun j => (y j ⬝ᵥ v)^2) := by
  let b := √(1+en v)
  have hp := Angle.nn v
  have hb : 0 < b := Real.sqrt_pos.mpr (by change 0 < 1+v ⬝ᵥ v; linarith)
  have hh : opLE (Grove.rowTest v) b := by
    intro u
    rw [Grove.test_row,mul_comm (b^2),show b^2 = 1 + en v from
      Real.sq_sqrt (add_nonneg zero_le_one hp)]
    exact (Angle.cs u v).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (Angle.nn _))
  have he := h.same (hh.normalize hb)
  simp only [test_scale,Grove.test_row,Moment.avg_mul] at he
  exact mul_left_cancel₀ (by positivity : (b⁻¹)^2 ≠ 0) he

theorem Aligned.purity (h : Aligned f U T x y) (i : X) (hi : i ∈ U) :
    Moment.avg U (fun j => (x j ⬝ᵥ x i)^2) = ((norm f U T)⁻¹)^2 := by
  rw [h.axis, ← avg_const h.col (((norm f U T)⁻¹)^2)]
  apply avg_congr
  intro j hj
  rw [dotProduct_comm,h.pair _ hi _ hj,mul_pow]
  have hh : (Paths.signed f i j)^2 = 1 := by
    cases he : f i j <;> norm_num [Paths.signed,he]
  rw [hh,mul_one]

end LogRank.Equinox
