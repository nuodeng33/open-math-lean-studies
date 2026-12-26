module

public import TR03.Lift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Conjugation of the actual prescribed spectrum by a single real rotation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι γ κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
  [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

theorem realize_rotation {D : Sq γ} {t : ℝ} (ht : 0 < t)
    (hd : ∀ x y, weight (fun _ => 1) D x y = if x = y then t else 0) (e : γ ≃ ι) :
    ∃ U : Ortho ι, ∀ (l : ι → ℝ) (x y : ι),
      t * gram l U x y = weight (l ∘ e) D (e.symm x) (e.symm y) := by
  let M : Sq ι := Matrix.of fun i j => D (e.symm i) (e.symm j) / Real.sqrt t
  have he (l : ι → ℝ) (x y : ι) :
      t * weight l M x y = weight (l ∘ e) D (e.symm x) (e.symm y) := by
    unfold weight
    rw [mul_sum]
    symm
    refine Fintype.sum_equiv e _ _ fun i => ?_
    simp only [M,of_apply,e.symm_apply_apply,Function.comp_apply]
    have hp := Real.sqrt_pos.mpr ht
    field_simp
    rw [Real.sq_sqrt ht.le]
  have hh : Mᵀ * M = 1 := by
    ext i j
    have hx := he (fun _ => 1) i j
    change _ = weight (fun _ => 1) D _ _ at hx
    rw [hd] at hx
    simp only [weight,one_mul,Equiv.apply_eq_iff_eq] at hx
    rw [Matrix.mul_apply,Matrix.one_apply]
    apply mul_left_cancel₀ ht.ne'
    simpa only [transpose_apply,Equiv.apply_eq_iff_eq,mul_ite,mul_zero,mul_one] using hx
  refine ⟨⟨M,(mem_orthogonalGroup_iff' _ _).mpr hh⟩,fun l x y => ?_⟩
  rw [gram_weight]
  exact he l x y

def label : Space γ κ ν → Option κ
  | .inl (_,j) => some j
  | .inr _ => none

namespace Flat
variable {z : γ} (W : Flat z) (V : Ortho κ) (l : Space γ κ ν → ℝ)

def contrast (z : γ) (l : Space γ κ ν → ℝ) (b : κ) :=
  ∑ i ∈ univ.erase z, l (.inl (i,b))

omit [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] in
theorem noise_diag (u : γ) (b : κ) : W.noise l u u b = contrast z l b := by
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,W.square,mul_one]

omit [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] in
theorem noise_le (hl : Positive l) (u v : γ) (b : κ) :
    W.noise l u u b + W.noise l v v b - W.noise l u v b - W.noise l v u b ≤
      4 * contrast z l b := by
  unfold noise contrast
  rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hp : (W.entry i u - W.entry i v)^2 ≤ 4 := by
    linarith only [W.square i u,W.square i v,sq_nonneg (W.entry i u+W.entry i v)]
  linarith only [mul_le_mul_of_nonneg_left hp (hl (.inl (i,b))).le]

end Flat
end TR03
