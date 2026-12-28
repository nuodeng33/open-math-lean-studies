module

public import LogRank.JetPairBound

/-! Coefficient estimates and translation of a polynomial by a second vector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable [Fintype Z]

theorem concat_bound (p q : Key Z d → ℝ) :
    concat p q ⬝ᵥ concat p q ≤ ((d:ℝ)+1) * ((p ⬝ᵥ p) * (q ⬝ᵥ q)) := by
  rw [← tens_sq]
  exact merge_bound _

theorem mix_bound (p q : Key Z d → ℝ) :
    mix p q ⬝ᵥ mix p q ≤ (4:ℝ)^d * ((p ⬝ᵥ p) * (q ⬝ᵥ q)) := by
  rw [← tens_sq]
  exact cut_transpose_bound _

theorem eval_cut (z w : Z → ℝ) (p : Key Z d → ℝ) :
    tens (eval z) (eval w) ⬝ᵥ (cut Z d *ᵥ p) = eval (z+w) ⬝ᵥ p := by
  rw [dotProduct_mulVec,← mulVec_transpose,cut_eval]

theorem eval_one (z : Z → ℝ) (d : ℕ) : eval z ⬝ᵥ one Z d = 1 := by
  classical
  simp [dotProduct,one,mul_ite,eval_empty]

end LogRank.Jet
