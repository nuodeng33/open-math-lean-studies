module

public import RA18.SparseUniversalThree
public import RA18.SparseSaturatedRank
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fin.VecNotation

/-! A positive plane and a single negative test certify a negative determinant. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Cubic
open Matrix Finset Saturated

variable {H : Frame 3 3} {x y z : Fin 3 → ℝ}

theorem symmetric (h : Hᵀ = H) (u v : Fin 3 → ℝ) :
    u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := by
  rw [dotProduct_mulVec,← mulVec_transpose,h,dotProduct_comm]

def leading (H : Frame 3 3) (x y : Fin 3 → ℝ) :=
  (x ⬝ᵥ (H *ᵥ x)) * (y ⬝ᵥ (H *ᵥ y)) - (x ⬝ᵥ (H *ᵥ y))^2

theorem plane (h : Hᵀ = H)
    (hp : Index.Two (fun u => u ⬝ᵥ (H *ᵥ u))) :
    ∃ x y, 0 < x ⬝ᵥ (H *ᵥ x) ∧ 0 < leading H x y := by
  obtain ⟨x,y,hu⟩ := hp
  have hx := hu 1 0 (Or.inl one_ne_zero)
  simp only [one_smul,zero_smul,add_zero] at hx
  refine ⟨x,y,hx,?_⟩
  let a := x ⬝ᵥ (H *ᵥ x)
  let b := x ⬝ᵥ (H *ᵥ y)
  have hv := hu (-b) a (Or.inr hx.ne')
  simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,symmetric h y x] at hv
  apply pos_of_mul_pos_right _ hx.le
  simp only [smul_eq_mul,b,a] at hv
  unfold leading
  linarith only [hv]

theorem scalar_det {a b c d e f : ℝ} (ha : 0 < a) (hc : 0 < a*c-b^2) (hf : f < 0) :
    a*c*f - a*e*e - b*b*f + b*e*d + d*b*e - d*c*d < 0 := by
  have hh : a*f - d^2 < 0 := by linarith only [mul_neg_of_pos_of_neg ha hf,sq_nonneg d]
  have he := mul_neg_of_pos_of_neg hc hh
  apply neg_of_mul_neg_right _ ha.le
  linarith only [he,sq_nonneg (a*e-b*d)]

theorem negative (h : Hᵀ = H) (ha : 0 < x ⬝ᵥ (H *ᵥ x)) (hc : 0 < leading H x y)
    (hf : z ⬝ᵥ (H *ᵥ z) < 0) : H.det < 0 := by
  let M : Frame 3 3 := Matrix.of ![x,y,z]
  let B := M * H * Mᵀ
  have ht (i j) : B i j = M i ⬝ᵥ (H *ᵥ M j) := by
    rw [dotProduct_mulVec]
    rfl
  have hs (i j) : B i j = B j i := by rw [ht,ht j,symmetric h]
  have hd : B.det < 0 := by
    rw [Matrix.det_fin_three,hs 1 0,hs 2 0,hs 2 1]
    simp only [ht]
    exact scalar_det ha hc hf
  rw [show B = M * H * Mᵀ from rfl,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at hd
  by_contra! hn
  exact hd.not_ge (by nlinarith only [mul_nonneg (sq_nonneg M.det) hn])

end RA18.Weight.Cubic
