module

public import LogRank.FlintTransport
public import LogRank.FlintScreen
public import LogRank.JadeInput

/-! The Hankel part and the additional measurements use the same soft cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Flint

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I : Type} [Fintype Z] [Fintype I] {d h K s : ℕ}
    {u g : Key Z h → ℝ} {F P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {R ρ ε δ α μ η : ℝ}

def prior (h : ℕ) : ℝ := ((16:ℝ)^h)^2 * ((h:ℝ)+1)

theorem prior_le (hu : en u ≤ 1) : Angle.mass (kernel u) ≤ prior h :=
  (Fold.kernel_mass u).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) hu) (sq_nonneg _))

theorem Joint.read_split (hf : Joint (kernel u) V R F) :
    down Z h * F = hankel u * (up Z h * pull (kernel u) R F) +
      down Z h * V * pull V R F := by
  conv_lhs => rw [hf.split]
  rw [Matrix.mul_add,← Matrix.mul_assoc, Fold.down_kernel,Matrix.mul_assoc,
    ← Matrix.mul_assoc (down Z h)]

theorem Joint.empty (hf : Joint (kernel u) V R F) (hz : ∀ i, V (Jet.empty Z h) i = 0)
    (i : Key Z h) : (down Z h * F) (Jet.empty Z h) i = 0 := by
  rw [hf.read_split]
  have hv (j) : (down Z h * V) (Jet.empty Z h) j = 0 := by
    rw [down,diagonal_mul,hz,mul_zero]
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
  simp [hankel_empty,hv]

theorem Joint.offset (hf : Joint (kernel u) V R F) (hv : Angle.mass V ≤ μ) :
    Angle.mass (down Z h * F - hankel u * (up Z h * pull (kernel u) R F)) ≤
      (R/2)^2 * μ := by
  rw [hf.read_split,add_sub_cancel_left]
  exact (hf.second.right_mul (sq_nonneg _) _).trans (mul_le_mul_of_nonneg_left
    ((adv_mass_left down_short _).trans hv) (sq_nonneg _))

theorem Joint.legal (hf : Joint (kernel u) V R F) (ht : Jade.Target P ε u)
    (hv : Cost (down Z h * V - P * (down Z h * V)) (η^2)) :
    Cost (down Z h * F - P * (down Z h * F))
      ((ε^2*((4:ℝ)^h)^2 + η^2) * (R/2)^2) := by
  have hw : Cost ((down Z h - P * down Z h) * kernel u) (ε^2*((4:ℝ)^h)^2) := by
    rw [Matrix.sub_mul,Matrix.mul_assoc,Fold.down_kernel,← Matrix.mul_assoc,← Matrix.sub_mul]
    exact ht.close.comp up_cost (sq_nonneg _)
  rw [← Matrix.mul_assoc,← Matrix.sub_mul]
  rw [← Matrix.mul_assoc,← Matrix.sub_mul] at hv
  exact hf.apply_defect (by positivity) (sq_nonneg _) hw hv

end LogRank.Flint
