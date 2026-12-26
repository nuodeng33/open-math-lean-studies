module

public import TR03.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Decomposition into the embedded core, independent group contrasts
and ungrouped coordinates for a single explicit rotation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι γ κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
  [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {z : γ}

def Rotates (W : Flat z) (V : Ortho κ) (e : Space γ κ ν ≃ ι) (R : Ortho ι) : Prop :=
  ∀ (l : ι → ℝ) (x y : ι),
    (Fintype.card γ : ℝ) * gram l R x y = weight (l ∘ e) (W.raw V) (e.symm x) (e.symm y)

def contrastPart (e : Space γ κ ν ≃ ι) (z : γ) (l : ι → ℝ) (R : Ortho ι) :=
  gram l R - gram (keep e z l) R

namespace Rotates
variable {W : Flat z} {V : Ortho κ} {e : Space γ κ ν ≃ ι} {R : Ortho ι}
  (hr : Rotates W V e R)

omit [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq κ] in
theorem on_kept_noise (W : Flat z) (e : Space γ κ ν ≃ ι) (l : ι → ℝ)
    (u v : γ) (b : κ) : W.noise (keep e z l ∘ e) u v b = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have hx := (mem_erase.mp hi).1
  rw [Function.comp_apply,keep_other e z l (by intro j; simp [hx]),zero_mul,zero_mul]

include hr

theorem at_groups (l : ι → ℝ) (u v : γ) (b d : κ) :
    (Fintype.card γ : ℝ) * gram l R (e (.inl (u,b))) (e (.inl (v,d))) =
      gram (Flat.topSpec z (l ∘ e)) V b d + if b = d then W.noise (l ∘ e) u v b else 0 := by
  rw [hr,e.symm_apply_apply,e.symm_apply_apply,Flat.block_weight]

theorem signal (l : ι → ℝ) : gram (keep e z l) R =
    mean e * gram (Flat.topSpec z (l ∘ e)) V * (mean e)ᵀ := by
  have ht : 0 < (Fintype.card γ : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  have he : Flat.topSpec z (keep e z l ∘ e) = Flat.topSpec z (l ∘ e) := funext (keep_top e z l)
  ext x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  apply mul_left_cancel₀ ht.ne'
  rcases x with ⟨u,b⟩ | i <;> rcases y with ⟨v,d⟩ | j
  · rw [hr.at_groups,he,on_kept_noise,mean_entry,mul_inv_cancel_left₀ ht.ne']
    simp
  · rw [hr,e.symm_apply_apply,e.symm_apply_apply,Flat.left_zero]
    simp [Matrix.mul_apply,mean_out]
  · rw [hr,e.symm_apply_apply,e.symm_apply_apply,Flat.right_zero]
    simp [Matrix.mul_apply,mean_out]
  rw [hr,e.symm_apply_apply,e.symm_apply_apply,Flat.out_weight]
  have hv : keep e z l (e (.inr i)) = 0 := keep_other _ _ _ (by intro b; simp)
  simp [hv,Matrix.mul_apply,mean_out]

theorem kills_mean (l : ι → ℝ) : contrastPart e z l R * mean e = 0 := by
  let p := keep e z (fun _ => 1)
  have he : Flat.topSpec z ((fun _ : ι => (1:ℝ)) ∘ e) = fun _ => 1 := rfl
  have hv : gram p R = mean e * (mean e)ᵀ := by
    unfold p
    rw [hr.signal,he,gram_const,Matrix.mul_one]
  have ht : 0 < (Fintype.card γ : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  have hu : (fun i => l i * p i) = fun i => keep e z l i * p i := by
    ext i
    unfold p keep
    split <;> simp
  have hh : contrastPart e z l R * gram p R = 0 := by
    rw [contrastPart,Matrix.sub_mul,gram_product,gram_product,hu,sub_self]
  rw [hv,← Matrix.mul_assoc] at hh
  have hx := congrArg (fun M => M * mean e) hh
  change contrastPart e z l R * mean e * (mean e)ᵀ * mean e = 0 * mean e at hx
  rwa [Matrix.mul_assoc,mean_iso e ht,Matrix.mul_one,Matrix.zero_mul] at hx

theorem noise_entry (l : ι → ℝ) (u v : γ) (b d : κ) :
    (Fintype.card γ : ℝ) * contrastPart e z l R (e (.inl (u,b))) (e (.inl (v,d))) =
      if b = d then W.noise (l ∘ e) u v b else 0 := by
  have he : Flat.topSpec z (keep e z l ∘ e) = Flat.topSpec z (l ∘ e) := funext (keep_top e z l)
  rw [contrastPart,Matrix.sub_apply,mul_sub,hr.at_groups,hr.at_groups,he,on_kept_noise]
  simp

end Rotates
end TR03
