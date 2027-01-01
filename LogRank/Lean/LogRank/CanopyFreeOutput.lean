module

public import LogRank.CanopyFreeBase

/-! The orthogonal output remainder costs only its squared operator norm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyFree

open Finset Real Matrix Jet Moment Module Compression Canopy
open scoped Classical
variable {K d e g p m n : ℕ} {R a b δ : ℝ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {U : Finset Y} {x : Y → H → ℝ} {Q : Matrix Z (H × L) ℝ}
    {A B P D : Matrix L L ℝ}

variable {W : Angle.Functions Z} {G : Angle.Frame W}

theorem frame_energy (G : Angle.Frame W) (z : Z → ℝ) :
    en z = en (G.Bᵀ *ᵥ z) + en (z - G.op *ᵥ z) := by
  have h₁ : en (G.Bᵀ *ᵥ z) = z ⬝ᵥ G.op *ᵥ z := by
    change test _ _ = _
    rw [test_cov,transpose_transpose]
    rfl
  have h₂ : en (G.op *ᵥ z) = z ⬝ᵥ G.op *ᵥ z := by
    change test _ _ = _
    rw [test_cov,G.trans,show G.op * G.op = G.op from G.idem]
  rw [en_sub,h₁,h₂]
  ring

theorem projected (hδ : 0 ≤ δ)
    (hc : ∀ w, test Qᵀ (w - G.op *ᵥ w) ≤ δ * en w) (v : H × L → ℝ) :
    test Q v ≤ test (G.Bᵀ * Q) v + δ * en v := by
  have hi : Square.Cost (Qᵀ * (1-G.op)) δ := by
    intro y
    rw [← mulVec_mulVec,sub_mulVec,one_mulVec]
    exact hc y
  have hh := hi.transp hδ v
  rw [transpose_mul,transpose_sub,transpose_one,G.trans,transpose_transpose,
    ← mulVec_mulVec,sub_mulVec,one_mulVec] at hh
  change en (Q *ᵥ v) ≤ en ((G.Bᵀ * Q) *ᵥ v) + _
  rw [frame_energy G,← mulVec_mulVec]
  exact add_le_add le_rfl hh

theorem weighted_add (x y : Z → ℝ) (ha : 0 < a)
    (hab : a*b = 1) :
    en (x+y) ≤ (1+a)*en x + (1+b)*en y := by
  have hp := en_nn (a • x - y)
  rw [en_sub,Square.en_factor,smul_dotProduct,smul_eq_mul] at hp
  have he : en (x+y) = en x + en y + 2*(x ⬝ᵥ y) := by
    simp only [en,add_dotProduct,dotProduct_add,dotProduct_comm y x]
    ring
  rw [he]
  apply le_of_mul_le_mul_left _ ha
  linarith only [hp,congrArg (fun s => s * en y) hab]

end LogRank.CanopyFree
