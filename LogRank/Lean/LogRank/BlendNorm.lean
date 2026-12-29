module

public import LogRank.BlendOptimum
public import LogRank.BlendInfimum

/-! Interpolate using the factorization price and pay for the true rank only when selecting probes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Blend

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression Grade LogRankConjecture
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a p : ℕ}
set_option exponentiation.threshold 70000


open Real

/-- J uses the real rank of the bit matrix. G uses the exact real
factorization norm of the corresponding sign matrix. -/
theorem uniform [Fintype X] [Fintype Y] (g : X → Y → Bool) :
    let J := 1+log (((commMatrix g).rank:ℝ)+1)
    let G := 1+log (gamma2 (Paths.signed g)+1)
    (detCommComplexity g:ℝ) ≤ exp (3400017000 * (√J+√(G*(1+log G)))) :=
  Price.uniform (le_add_of_nonneg_left (gamma_nn _)) (price_of_gamma (lt_add_one _))

theorem improved [Fintype X] [Fintype Y] (g : X → Y → Bool)
    (h : let J := 1+log (((commMatrix g).rank:ℝ)+1)
         let G := 1+log (gamma2 (Paths.signed g)+1)
         G*(1+log J) ≤ J) :
    let J := 1+log (((commMatrix g).rank:ℝ)+1)
    (detCommComplexity g:ℝ) ≤ exp (6800034000 * √J) := by
  intro J
  let G := 1+log (gamma2 (Paths.signed g)+1)
  change G*(1+log J) ≤ J at h
  have hj : 1 ≤ J := le_add_of_nonneg_right (log_nonneg (by simp))
  have hg : 1 ≤ G := le_add_of_nonneg_right (log_nonneg (le_add_of_nonneg_left (gamma_nn _)))
  have hp : 0 < G := zero_lt_one.trans_le hg
  have he : G ≤ J := (le_mul_of_one_le_right hp.le (le_add_of_nonneg_right (log_nonneg hj))).trans h
  have hx : √(G*(1+log G)) ≤ √J :=
    sqrt_le_sqrt ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (log_le_log hp he)) hp.le).trans h)
  apply (uniform g).trans
  apply exp_le_exp_of_le
  change 3400017000 * (√J+√(G*(1+log G))) ≤ _
  linarith only [hx]

end LogRank.Blend
