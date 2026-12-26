module

public import TR03.Labels
public import TR03.Remainder
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Verification of the observation hypotheses for the exact covariance. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι γ κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
  [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {z : γ}
  {W : Flat z} {V : Ortho κ} {e : Space γ κ ν ≃ ι} {R : Ortho ι}
  {l : ι → ℝ} {a : ℝ}

omit [Fintype γ] [DecidableEq γ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] in
theorem contrast_psd (hl : Positive l) : (contrastPart e z l R).PosSemidef := by
  apply gram_order
  intro i
  unfold keep
  split
  · exact le_rfl
  exact (hl i).le

def reading (e : Space γ κ ν ≃ ι) (I : Finset ι) (i : I) := label (e.symm i.val)

namespace Rotates
variable (hr : Rotates W V e R)
include hr

theorem separate (l : ι → ℝ) (x y : ι) (h : label (e.symm x) ≠ label (e.symm y)) :
    (Fintype.card γ : ℝ) * contrastPart e z l R x y = 0 := by
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [e.symm_apply_apply,e.symm_apply_apply] at h
  rcases x with ⟨u,b⟩|i <;> rcases y with ⟨v,d⟩|j
  · have he : b ≠ d := fun he => h (congrArg some he)
    rw [hr.noise_entry,ite_eq_right he]
  · rw [contrastPart,Matrix.sub_apply,mul_sub,hr,hr,e.symm_apply_apply,e.symm_apply_apply,
      Flat.left_zero,Flat.left_zero,sub_zero]
  · rw [contrastPart,Matrix.sub_apply,mul_sub,hr,hr,e.symm_apply_apply,e.symm_apply_apply,
      Flat.right_zero,Flat.right_zero,sub_zero]
  exact (h rfl).elim

theorem together (hW : W.PairFloor (l ∘ e) a) (x y : ι) (b : κ)
    (hx : label (e.symm x) = some b) (hy : label (e.symm y) = some b) :
    let d := fun u v => (Fintype.card γ : ℝ) * contrastPart e z l R u v
    d x x = d y y ∧ 2*a ≤ d x x + d x y := by
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  rw [e.symm_apply_apply] at hx hy
  rcases x with ⟨u,i⟩|i
  · rcases y with ⟨v,j⟩|j
    · change some i = some b at hx
      change some j = some b at hy
      have hi := Option.some.inj hx
      have hj := Option.some.inj hy
      subst i j
      simp only [hr.noise_entry,ite_true,Flat.noise_diag,true_and]
      exact hW.noise_bound b u v
    contradiction
  contradiction

theorem noise_cost (hl : Positive l) (ha : 0 ≤ a) (hW : W.PairFloor (l ∘ e) a) (I : Finset ι) :
    let D := coeff γ • clean (reading e I) (frequent (reading e I))
    (principal (contrastPart e z l R) I - a • (Dᵀ*D)).PosSemidef := by
  let s := (Fintype.card γ : ℝ)
  let q := reading e I
  have hs : 0 < s := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  let C := principal (contrastPart e z l R) I
  have hc : C.PosSemidef := principal_psd (contrast_psd hl) I
  have hu := noise_proved (↥I) κ q (frequent q) a (s • C) ha (hc.smul hs.le)
    (fun i j hij => hr.separate l i.val j.val hij) (unfrequent q)
    (fun i j b hi hj => hr.together hW i.val j.val b hi hj)
  have hv := hu.smul (inv_nonneg.mpr hs.le)
  rw [smul_sub,smul_smul,inv_mul_cancel₀ hs.ne',one_smul,smul_smul] at hv
  dsimp only
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul (coeff γ),coeff_sq,smul_smul,
    mul_comm a]
  exact hv

theorem reads (hl : Positive l) (ha : 0 ≤ a) (hW : W.PairFloor (l ∘ e) a) (I : Finset ι) :
    Reads (gram l R) (contrastPart e z l R) (gram (Flat.topSpec z (l ∘ e)) V) (mean e)
      I (seen (reading e I)) (frequent (reading e I))
      (coeff γ • clean (reading e I) (frequent (reading e I))) a := by
  have hs : 0 < (Fintype.card γ : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  refine ⟨mean_iso e hs,?_,?_,hr.kills_mean l,hr.noise_cost hl ha hW I,
    clean_touched _ _,clean_extra _ ?_⟩
  · rw [← hr.signal,contrastPart,add_sub_cancel]
  · have hv := (contrast_psd (e := e) (z := z) (R := R) hl).isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at hv
  intro b i
  simp [Matrix.mul_apply,inc,mean,reading,mul_ite,Function.swap]
  rfl

end Rotates

end TR03
