module

public import LogRank.SwapDualPair

/-! Exact duality for the price at one anchor with a fixed label list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] [Fintype X]
  {a : X → I → ℝ} {g : X → J → ℝ} {x : X}

theorem bound_of {D : J → Matrix I I ℝ}
    (hs : 0 ≤ s) (hd : Budget D (s^2)) (he : Reads a g x D) :
    Bound a g x s := by
  intro v
  apply le_trans _ (Budget_pair hs hd _)
  change (∑ i, v i ⬝ᵥ (a i-a x)) ≤
    ((∑ i, vecMulVec (a i) (tensor (v i) (g i-g x))) * (flatten D)ᵀ).trace
  rw [Matrix.sum_mul,Matrix.trace_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by
    rw [outer_pair,blocks_read]
    exact he i (v i))

theorem bound_iff (a : X → I → ℝ) (g : X → J → ℝ) (x : X) (k : ℕ) :
    Bound a g x (√k) ↔ Ready a g x k := by
  refine ⟨Bound.ready, ?_⟩
  rintro ⟨D,he,hd⟩
  exact bound_of (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by positivity)]; exact hd) he

end LogRank.SwapDual
