module

public import LogRank.GradeCharge
public import LogRank.JetDampFit
public import LogRank.SquareAdvBundle

/-! Apply the left damping to the new auxiliary index before projecting the residual. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}


variable [Fintype Z] (γ β : ℝ)

def divide (P : Matrix (Key Z d) I ℝ) : Matrix (Key Z d) (Key Z d × I) ℝ :=
  Matrix.of fun a u => ((skewCut Z d γ β)ᵀ * P) (u.1,a) u.2

theorem divide_apply (P : Matrix (Key Z d) I ℝ) (a c : Key Z d) (i : I) :
    divide γ β P c (a,i) = (γ^a.val.length)⁻¹ * spread (damp Z d β * P) c (a,i) := by
  change ((skewCut Z d γ β)ᵀ * P) (a,c) i = _ * (cut Z d * (damp Z d β * P)) (a,c) i
  have he : (leftD Z d γ)ᵀ = leftD Z d γ := by
    ext ⟨u,v⟩ ⟨j,l⟩
    change damp Z d γ j u * (1 : Matrix (Key Z d) (Key Z d) ℝ) l v =
      damp Z d γ u j * (1 : Matrix (Key Z d) (Key Z d) ℝ) v l
    exact congrArg₂ (· * ·) (congrArg (fun M => M u j) (damp_symm Z d γ))
      (congrArg (fun M => M v l) (transpose_one (α := ℝ) (n := Key Z d)))
  change ((damp Z d β * (cut Z d)ᵀ * leftD Z d γ)ᵀ * P) (a,c) i = _
  rw [transpose_mul,transpose_mul,he,transpose_transpose,damp_symm,
    Matrix.mul_assoc,Matrix.mul_assoc]
  exact leftD_apply γ ((cut Z d * (damp Z d β * P)).col i) a c

theorem spun_divide [Fintype L] (C : Matrix L (Key Z d) ℝ)
    (P : Matrix (Key Z d) I ℝ) :
    spun (C * divide γ β P) = damp Z d γ * spun (C * spread (damp Z d β * P)) := by
  ext a ⟨l,i⟩
  rw [damp_mul,spun_apply,spun_apply,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro c _
  rw [divide_apply,mul_left_comm]

theorem divide_mass [Fintype I] (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (P : Matrix (Key Z d) I ℝ) : Angle.mass (divide γ β P) ≤ Angle.mass P := by
  have hm : Angle.mass (divide γ β P) = Angle.mass ((skewCut Z d γ β)ᵀ * P) := by
    simp only [Angle.mass_sum,Fintype.sum_prod_type,divide,of_apply]
    rw [sum_comm]
  rw [hm]
  exact adv_mass_left (skew_cut_contractive Z d hγ hβ).trans P

theorem divide_rank [Fintype I] (P : Y → Matrix (Key Z d) I ℝ) :
    listRank (fun y => flat (divide γ β (P y))) ≤ listRank (fun y => flat (P y)) := by
  let f : Key Z d × Key Z d × I → Duo Z d × I := fun u => ((u.2.1,u.1),u.2.2)
  exact (listRank_reindex f (fun y => flat ((skewCut Z d γ β)ᵀ * P y))).trans
    (listRank_matrix _ _)

end LogRank.Grade
