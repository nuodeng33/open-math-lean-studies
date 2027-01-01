module

public import LogRank.JetAdvCost

/-! Pulling a signed response through two invertible contractions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {Q : Matrix Z (H × L) ℝ} {C W : Matrix H H ℝ} {D R : Matrix L L ℝ}

def board (Q : Matrix Z (H × L) ℝ) (z : Z → ℝ) : Matrix H L ℝ :=
  Matrix.of fun i j => (Qᵀ *ᵥ z) (i,j)

omit [Fintype H] [Fintype L] in
theorem board_flat (Q : Matrix Z (H × L) ℝ) (z : Z → ℝ) :
    flat (board Q z) = Qᵀ *ᵥ z := rfl

theorem board_charge (hq : Contractive Q) (hc : Contractive C) (hd : Contractive D)
    {z : Z → ℝ} (hz : z ⬝ᵥ z ≤ 1) :
    Angle.mass (C * board Q z * Dᵀ) ≤ 1 := by
  refine (Jet.adv_mass_right hd.trans _).trans ((Jet.adv_mass_left hc _).trans ?_)
  rw [← flat_mass,board_flat]
  exact (hq.trans z).trans hz

theorem board_read (Q : Matrix Z (H × L) ℝ) (z : Z → ℝ) (x : H → ℝ) (y : L → ℝ) :
    z ⬝ᵥ Q *ᵥ tens x y = x ⬝ᵥ board Q z *ᵥ y := by
  rw [adjoint]
  simp only [dotProduct,tens,board,Matrix.mulVec,Matrix.of_apply,
    Fintype.sum_prod_type,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem tilted_read (hw : Cᵀ * W = 1) (hr : Dᵀ * R = 1)
    (Q : Matrix Z (H × L) ℝ) (z : Z → ℝ) (x : H → ℝ) (y : L → ℝ) :
    z ⬝ᵥ Q *ᵥ tens x y =
      (W *ᵥ x) ⬝ᵥ (C * board Q z * Dᵀ) *ᵥ (R *ᵥ y) := by
  rw [board_read,← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec y,hr,one_mulVec,
      adjoint C,mulVec_mulVec,hw,one_mulVec]

end LogRank.FacetFlow
