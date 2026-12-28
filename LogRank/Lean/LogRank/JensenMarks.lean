module

public import LogRank.BranchMarks

/-! On a fixed row or column the protocol potential reads
as twice the signed entropy of active leaf weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {E : Pieces (colorMatrix f b) n}

def ent (u : ℝ) := -2*u*log u

def loss (z : ℝ) (u v : Fin n → ℝ) :=
  ∑ i, ent ((1-z)*u i + z*v i)

theorem pure (he : Binary E) (x y) : E.estimate (point x) (point y) = 0 := by
  simp only [Pieces.estimate,avg_point]
  apply sum_eq_zero
  intro i _
  rcases he.1 i x with hx|hx <;> rcases he.2 i y with hy|hy <;> simp [charge,hx,hy]

theorem row_loss (he : Binary E) (z : ℝ) (x x' y) :
    rowGap E.estimate z x x' y = loss z (marks E x y) (marks E x' y) := by
  simp only [rowGap,pure he,mul_zero,add_zero,zero_sub]
  simp only [Pieces.estimate,avg_point,avg_chord,← sum_neg_distrib,loss]
  apply sum_congr rfl
  intro i _
  rcases he.2 i y with h|h <;> simp [marks,ent,charge,h]

theorem col_loss (he : Binary E) (z : ℝ) (x y y') :
    colGap E.estimate z x y y' = loss z (marks E x y) (marks E x y') := by
  simp only [colGap,pure he,mul_zero,add_zero,sub_zero]
  simp only [Pieces.estimate,avg_point,avg_chord,loss]
  apply sum_congr rfl
  intro i _
  rcases he.1 i x with h|h <;> simp [marks,ent,charge,h]

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
theorem loss_self (he : Binary E) (z : ℝ) (x y) :
    loss z (marks E x y) (marks E x y) = 0 := by
  apply sum_eq_zero
  intro i _
  rcases marked he x y i with h|h <;> rw [h] <;>
    simp [ent,show 1-z+z = 1 by ring]

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
theorem loss_off (he : Binary E) (z : ℝ) (h : f x y = b) :
    loss z (marks E x y) 0 = ent (1-z) := by
  have hh (i) : ent ((1-z)*marks E x y i+z*(0 : Fin n → ℝ) i) =
      ent (1-z)*marks E x y i := by
    rcases marked he x y i with hv|hv <;> simp [hv,ent]
  unfold loss
  simp only [hh,← mul_sum,mark_on h,mul_one]

theorem ent_bound (hz : z < 1) : ent (1-z) ≤ 2*z := by
  have hh : 0 < 1-z := by linarith
  have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hh)) hh.le
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hh.ne'] at ht
  unfold ent
  linarith

end LogRank.Corners
