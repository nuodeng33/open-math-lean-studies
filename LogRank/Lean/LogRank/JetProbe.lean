module

public import LogRank.JetReadError

/-! A full array of appended probes gives a dimension-independent summed bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {X : Type} [Fintype Z] (z : X → Z → ℝ)
  (R : X → Matrix (Key Z d) (Key Z d) ℝ) (x : X) {S : ℝ}

theorem append_probe_projected (hS : 0 < S) (w : Key (W Z d) d → ℝ) :
    (∑ p, let v := mix ((h z R x).col p) ((B z R S x)ᵀ *ᵥ w)
          (v - E z x *ᵥ v) ⬝ᵥ (v - E z x *ᵥ v)) ≤
      (4:ℝ)^d / S^2 * test (E (widen z R S) x) w := by
  refine le_trans ?_ (bill_bound S (E (widen z R S) x *ᵥ w))
  refine sum_le_sum fun p _ => ?_
  have he := append_residual z R x hS w p
  dsimp only at he ⊢
  rw [he]
  exact proj_residual (E_symm _ _) (E_idem _ _) _

theorem append_probe (hS : 0 < S) (w : Key (W Z d) d → ℝ) :
    (∑ p, let v := mix ((h z R x).col p) ((B z R S x)ᵀ *ᵥ w)
          (v - E z x *ᵥ v) ⬝ᵥ (v - E z x *ᵥ v)) ≤
      (4:ℝ)^d / S^2 * (w ⬝ᵥ w) :=
  (append_probe_projected z R x hS w).trans
    (mul_le_mul_of_nonneg_left (E_contractive _ _ _) (by positivity))

end LogRank.Jet
