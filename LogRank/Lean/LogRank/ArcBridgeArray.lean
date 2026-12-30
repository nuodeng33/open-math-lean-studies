module

public import LogRank.ArcBridgeBoth

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z : Type} [Fintype Z] {d : ℕ}
    {a b : ℝ} {P M C U : Op Z d} {W : Bi Z d}

theorem array_strokes_ce (r : ℝ) (H M U : Op Z d) (f : Coef Z d)
    (s h : ℕ) (g : Option (Key Z d) → ℂ) :
    ce (fun p => Swap.array r H M U f s h 0 p g) =
      ce (fun p => strokes r M H f s h p g) := by
  rw [ce,ce,Fintype.sum_prod_type]
  simp only [Swap.array,Swap.paired,cuts,Fintype.sum_unique,strokes]

theorem array_bridge_ce (r : ℝ) (H : Op Z d) (f : Coef Z d)
    (s h n : ℕ) (g : Option (Key Z d) → ℂ)
    (he : C = M*P) (hp : Cost Pᵀ (a^2))
    (hu : U = probePair M * Wᵀ) (hw : Cost W (b^2)) :
    ce (fun p => Swap.array r H C U f s h n p g) ≤
      ((a^2)^h * (b^2)^n) * ce (fun p => strokes r M H f s (h+2*n) p g) := by
  have ht (v : Coef Z d) :
      Swap.tally C U v h n ≤ ((a^2)^h * (b^2)^n) * Swap.tally M U v (h+2*n) 0 := by
    rw [mul_assoc]
    exact (both_moved (U := U) v h n he hp).trans
      (mul_le_mul_of_nonneg_left (both_combined v h n hu hw) (by positivity))
  rw [← array_strokes_ce r H M U,Swap.array_ce,Swap.array_ce,mul_add]
  exact add_le_add (ht _) (ht _)

theorem array_bridge_four (r : ℝ) (H : Op Z d) (f : Coef Z d)
    (s h n : ℕ) (he : C = M*P) (hp : Cost Pᵀ (a^2))
    (hu : U = probePair M * Wᵀ) (hw : Cost W (b^2)) :
    four d (Swap.array r H C U f s h n) ≤
      a^(4*h) * b^(4*n) * four d (strokes r M H f s (h+2*n)) := by
  have eq (c : ℝ) (j : ℕ) : ((c^2)^j)^2 = c^(4*j) := by
    rw [← pow_mul,← pow_mul,show 2*(j*2) = 4*j by omega]
  rw [four_sum,four_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hc := array_bridge_ce r H f s h n (coord x) he hp hu hw
  have hs := pow_le_pow_left₀ (ce_pos _) hc 2
  rw [mul_pow,mul_pow,eq,eq] at hs
  exact (mul_le_mul_of_nonneg_left hs (prob_nn _)).trans_eq (mul_left_comm _ _ _)

end LogRank.Square.Fast.Arc
