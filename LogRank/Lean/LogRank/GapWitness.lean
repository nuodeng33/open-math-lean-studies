module

public import LogRank.GapPrice
public import LogRank.GapData

/-! A five-point instance forces a cost at the same exponential scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square

theorem lower (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (l : ℕ) :
    ∃ (v : W → ℝ) (p : Inputs A B W W → ℝ), en v ≤ 1 ∧
      v ∈ positive point none ∧ SymInput p ∧ en p = 1 ∧
      (Fintype.card A:ℝ) * ((Fintype.card B:ℝ)+1) / (169*256^l) ≤
        energy (fun _ => Exchange.pair v 0 l) p := by
  refine ⟨vector l,base A B (atom true) (doubleWord false),vec_small l,output_mem l,
    base_sym _ _ _ _,base_norm _ _ _ _,?_⟩
  apply le_trans _ (pure_lower A B (atom true) (atom true) (doubleWord false)
    (Exchange.pair (vector l) 0 l))
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hit_price l) (by positivity)

end LogRank.Gap
