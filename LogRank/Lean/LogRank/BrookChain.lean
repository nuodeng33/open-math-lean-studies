module

public import LogRank.BrookChainBands
public import LogRank.BrookChainEval
public import LogRank.BrookRatesBands

/-! Uniformly priced reversal with simultaneous time-dependent weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ} {v : Coef Z d}

open Sobolev Real
variable {J : Type} [Fintype J] [DecidableEq J]
    {A : Matrix (Key Z d) (Key Z d × J) ℝ} {a : ℝ}

theorem ChainBound.rates (h : ChainBound ((Q v)ᵀ * kernel v) A a) (N : ℕ) (t : ℝ) :
    Cost (Exchange.turn
      (diagonal (fun o => if band v N o ≤ N then
        W (bandTime (N+1)) (band v N o) t / √(b (band v N o) t) else 0) * A *
        kronecker (diagonal (fun i => if band v N i = 0 then 0 else √(b (band v N i) t)))
          (1 : Matrix J J ℝ))) (a^2 * 64^2) := by
  obtain ⟨C,ho,hc⟩ := W_preimage v N t
  have ha := b_residual v N t
  refine (h.turn_cost (C := C) (by rw [diagonal_transpose, ho])
    (a := (32 / exp t)^2) (by rw [diagonal_transpose]; exact ha) hc (sq_nonneg _)).weaken ?_
  field_simp
  exact le_of_eq (by ring)

end LogRank.Square.Fast.Brook
