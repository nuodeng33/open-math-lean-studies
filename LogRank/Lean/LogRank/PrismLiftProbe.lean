module

public import LogRank.PrismLiftBase

/-! A single bounded adjoint coefficient controls the matrix response by the probe. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PrismLift

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K e q m : ℕ}

variable {H L Z I Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype I]
    {Q : Matrix Z (H × L) ℝ} {U : Finset Y}

variable {B : Matrix H L ℝ} {z : Z → ℝ}

omit [Fintype H] in
theorem response_eq (he : flat B = Qᵀ *ᵥ z) (w : L → ℝ) :
    B *ᵥ w = (sectionAt Q w)ᵀ *ᵥ z := by
  funext i
  have hh (j : L) : B i j = ∑ l, Q l (i,j)*z l := congrFun he (i,j)
  simp only [mulVec,dotProduct,hh,sectionAt,transpose_apply,of_apply,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem response_le (R : Matrix H I ℝ) (w : L → ℝ)
    (he : flat B = Qᵀ *ᵥ z) (hz : z ⬝ᵥ z ≤ 1) :
    test (Rᵀ * B) w ≤ probe Q R w := by
  have hh := test_mass (sectionAt Q w * R)ᵀ hz
  rw [Angle.mass_trans,transpose_mul,test,← mulVec_mulVec,← response_eq he] at hh
  rw [test,← mulVec_mulVec,probe_mass]
  exact hh

theorem response_unit (hQ : Contractive Q)
    (he : flat B = Qᵀ *ᵥ z) (hz : z ⬝ᵥ z ≤ 1) :
    flat B ⬝ᵥ flat B ≤ 1 := by
  rw [he]
  exact (hQ.trans _).trans hz

theorem input_short {R : Matrix H I ℝ} (hr : Angle.mass R ≤ 1) :
    Contractive Rᵀ := by
  intro v
  have hh := (Square.mass_cost Rᵀ).weaken ((Angle.mass_trans _).trans_le hr) v
  rw [one_mul] at hh
  exact hh

end LogRank.PrismLift
