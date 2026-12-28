module

public import LogRank.GradeEmbed

/-! Move the asymmetric part of the dilation between the measurement and the auxiliary column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}


open Rounds
variable [Fintype Z] {γ β D : ℝ}

theorem damp_cancel (hγ : 0 < γ) (H : Matrix (Key Z d) L ℝ) :
    damp Z d γ * (damp Z d (D/γ) * H) = damp Z d D * H := by
  ext a i
  rw [damp_mul,damp_mul,damp_mul,← mul_assoc,← mul_inv,← mul_pow,
    mul_div_cancel₀ _ hγ.ne']

theorem bundle_divide (J₀ : Matrix V (Key Z d) ℝ) (G : Matrix (Key Z d) L ℝ)
    (γ β : ℝ) (P : Matrix (Key Z d) I ℝ) :
    Square.bundle (damp Z d γ * G) (J₀ * spread (damp Z d β * P)) =
      Square.bundle G (J₀ * divide γ β P) := by
  ext v ⟨l,i⟩
  simp only [Square.bundle,of_apply,damp_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [divide_apply]
  ring

theorem lift_split (Z : Type) [Fintype Z] (d : ℕ)
    (hγ : 0 < γ) (H : Matrix (Key (W Z d) d) L ℝ) :
    (J Z d)ᵀ * (damp (W Z d) d D * H) =
      damp Z d γ * (damp Z d (D/γ) * ((J Z d)ᵀ * H)) := by
  have he : (J Z d)ᵀ * damp (W Z d) d D = damp Z d D * (J Z d)ᵀ := by
    ext u v
    rw [damp_mul,mul_damped,transpose_apply]
    by_cases hv : v = old u
    · subst v
      rw [Square.old_length,mul_comm]
    simp [J,hv]
  rw [damp_cancel hγ,← Matrix.mul_assoc,he,Matrix.mul_assoc]

end LogRank.Grade
