module

public import LogRank.ArcSwapTally

/-! The two real energies give a fourth-moment estimate and allow either
end of the mixed list to be read out directly. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Swap

open Equiv Finset Real Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z U V : Type} [Fintype Z] [Fintype U] [Fintype V] {d k h n m s : ℕ}
    {H G J : Op Z d} {f : Coef Z d} {r t u a b C X : ℝ}

variable {M : Rect Z d U} {Q : Rect Z d V}

theorem four_step (he : Step M Q u) (r : ℝ) (H : Op Z d) (f : Coef Z d) (s n m : ℕ) :
    four d (array r H M Q f s (n+1) m) ≤
      8*(four d (array r H M Q f s n (m+1)) +
        (16*u^2)^2 * four d (array r H M Q f s (n+2) m)) := by
  rw [four_sum,four_sum,four_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm ((16*u^2)^2),← mul_add,mul_left_comm (8:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (prob_nn _)
  have ht :
      ce (fun p => array r H M Q f s (n+1) m p (coord z)) ≤
        2*(ce (fun p => array r H M Q f s n (m+1) p (coord z)) +
          16*u^2 * ce (fun p => array r H M Q f s (n+2) m p (coord z))) := by
    rw [array_ce,array_ce,array_ce]
    exact (add_le_add
      (tally_step he (fun a => (scan r H f s (coord z) a).re) n m)
      (tally_step he (fun a => (scan r H f s (coord z) a).im) n m)).trans_eq (by ring)
  apply (pow_le_pow_left₀ (ce_pos _) ht 2).trans
  rw [← mul_pow]
  exact (show ∀ a b : ℝ, (2*(a+b))^2 ≤ 8*(a^2+b^2) from fun a b => by
    nlinarith only [sq_nonneg (a-b)]) _ _

theorem four_end (r : ℝ) (H : Op Z d) (M : Rect Z d U) (Q : Rect Z d V)
    (f : Coef Z d) (s n : ℕ) :
    four d (array r H M Q f s n 0) = four d (strokes r M H f s n) := by
  simp only [four,Fintype.sum_prod_type,Fintype.sum_unique,array,paired,cuts,strokes]

theorem four_start (r : ℝ) (H : Op Z d) (M : Rect Z d U) (Q : Rect Z d V)
    (f : Coef Z d) (s m : ℕ) :
    four d (array r H M Q f s 0 m) = four d (strokes r Q H f s m) := by
  simp only [four,Fintype.sum_prod_type,Fintype.sum_unique,array,paired,cuts,strokes]

end LogRank.Square.Fast.Arc.Swap
