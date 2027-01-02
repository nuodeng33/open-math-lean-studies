module

public import LogRank.FoldAngle

/-! At a maximum of an absolute symmetric pairing both the sum and difference attain the quadratic bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Compression Square


open Fold (size size_nn size_sq ray ray_le ray_unit)
variable {I : Type} [Fintype I] {x y : I → ℝ} {M : ℝ} {q : (I → ℝ) → ℝ}

theorem expand (v : I → ℝ) : size v • ray v = v := by
  rcases (size_nn v).eq_or_lt with h|h
  · have hv : en v = 0 := (size_sq v).symm.trans (by rw [← h]; norm_num)
    rw [← h,zero_smul]
    exact (dotProduct_self_eq_zero.mp hv).symm
  rw [ray,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

theorem quad_bound (hc : ∀ (a : ℝ) v, q (a • v) = a^2*q v)
    (hb : ∀ v, en v ≤ 1 → |q v| ≤ M) (x : I → ℝ) :
    |q x| = en x * |q (ray x)| ∧ |q x| ≤ en x * M := by
  have he := hc (size x) (ray x)
  rw [expand,size_sq] at he
  rw [he,abs_mul,abs_of_nonneg (en_nn x)]
  exact ⟨rfl,mul_le_mul_of_nonneg_left (hb _ (ray_le x)) (en_nn _)⟩

theorem parallel (x y : I → ℝ) :
    en (x+y) + en (x-y) = 2*en x + 2*en y := by
  simp only [en,sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add]
  ring

theorem tight (hx : en x ≤ 1) (hy : en y ≤ 1) (hm : 0 ≤ M)
    (hc : ∀ (a : ℝ) v, q (a • v) = a^2*q v) (hb : ∀ v, en v ≤ 1 → |q v| ≤ M)
    (he : 4*M ≤ |q (x+y)-q (x-y)|) :
    |q (x+y)| = en (x+y) * M ∧ |q (x-y)| = en (x-y) * M := by
  have h := he.trans (abs_sub _ _)
  have ha : en (x+y)*M + en (x-y)*M ≤ 4*M := by
    rw [← add_mul,parallel]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx,hy]) hm
  have hp := (quad_bound hc hb (x+y)).2
  have hn := (quad_bound hc hb (x-y)).2
  constructor <;> linarith only [ha,h,hp,hn]

end LogRank.Jade
