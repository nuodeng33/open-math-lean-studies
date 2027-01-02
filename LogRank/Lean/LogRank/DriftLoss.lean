module

public import LogRank.FrostPass

/-! Control a whole matrix of tests by a prescribed factor plus the actual residual. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Drift

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}

theorem mass_pair (A B : Matrix H L ℝ) :
    Angle.mass (A+B) ≤ 2 * (Angle.mass A + Angle.mass B) := by
  rw [Square.mass_cols,Square.mass_cols,Square.mass_cols,← sum_add_distrib,Finset.mul_sum]
  exact sum_le_sum fun j _ => en_add (A.col j) (B.col j)

/-- The right factor may depend on all later choices. -/
theorem factor_loss {Q : Matrix H I ℝ} {R : Matrix H Z ℝ}
    (h : opLE Q τ) (hR : opLE (Rᵀ * Q) ξ) (A : Matrix H L ℝ)
    (C : Matrix Z L ℝ) :
    Angle.mass (Aᵀ * Q) ≤
      2 * (ξ^2 * Angle.mass C + τ^2 * Angle.mass (A - R*C)) := by
  have h₁ : Angle.mass (Cᵀ * (Rᵀ * Q)) ≤ ξ^2 * Angle.mass C := by
    have h₂ : Cost (Rᵀ * Q) (ξ^2) := hR
    simpa only [Angle.mass_trans] using h₂.right_mul (sq_nonneg _) Cᵀ
  have h₃ : Angle.mass ((A-R*C)ᵀ * Q) ≤ τ^2 * Angle.mass (A-R*C) := by
    have h₂ : Cost Q (τ^2) := h
    simpa only [Angle.mass_trans] using h₂.right_mul (sq_nonneg _) (A-R*C)ᵀ
  have he : Aᵀ * Q = Cᵀ * (Rᵀ * Q) + (A-R*C)ᵀ * Q := by
    rw [transpose_sub,transpose_mul,Matrix.sub_mul,Matrix.mul_assoc,add_sub_cancel]
  rw [he]
  exact (mass_pair _ _).trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) (by norm_num))

theorem projected {x : X} (G₀ : Matrix (Key Z d) L ℝ)
    (A : Matrix V (Key Z d × I) ℝ)
    (hp : ∀ i, G₀.col i ∈ pos w G z x) :
    Angle.mass (bundle G₀ A) =
      Angle.mass (G₀ᵀ * (F₀ (d := d) w G z x * spun A)) := by
  have hu : F₀ (d := d) w G z x * G₀ = G₀ := by
    ext a i
    exact congrFun (F₀_fix w G z x (hp i)) a
  have hf : G₀ᵀ * F₀ (d := d) w G z x = G₀ᵀ := by
    simpa only [transpose_mul,F₀_symm] using congrArg transpose hu
  rw [← Matrix.mul_assoc,hf,bundle_mass]

end LogRank.Drift
