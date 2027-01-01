module

public import LogRank.CanopyScale

/-! A cost above the square root logarithmic exponential threshold forces both tensor estimates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}
variable {k n d e g p q m : ℕ}

variable {r a b : ℕ}

set_option exponentiation.threshold 500000

variable [Fintype X] [Fintype Y]

theorem forced (hd : 1000000 ≤ d) (hf : (commMatrix f).rank ≤ r)
    (hc : target d r < (detCommComplexity f:ℝ)) :
    ∃ e K q : ℕ, 2^256 ≤ K ∧ (K:ℝ)^204009 ≤ target d r ∧
      r+1 ≤ K^q ∧ 2403 * q ≤ e ∧ e ≤ K ∧
      0 < q ∧ (q:ℝ) ≤ 4002 * √(log ((r:ℝ)+1)) ∧ Required f K 8 e q r := by
  have h0 : detCommComplexity f ≤ r+1 := (computes_rank_succ f).cost_le.trans
    (Nat.add_le_add_right (by rwa [matrix_eq] at hf) _)
  have h1 : target d r < (r:ℝ)+1 := hc.trans_le (by exact_mod_cast h0)
  obtain ⟨e,g,K,q,hk,he,hb,hc',hq,hu,hq',hl⟩ := choose_base hd h1
  have hqk : q ≤ K :=
    ((Nat.le_mul_of_pos_left q (by decide : 0 < 2403)).trans hu).trans hb.exponent
  refine ⟨e,K,q,hk,hc',hq,hu,hb.exponent,hq',hl,?_⟩
  have hp : 0 < K := hb.pos
  have hstep := protocol_or_tests hk he hb (by decide : 1 ≤ 8) hq hf
    (stake_cap hp hqk hq) (by positivity : 0 < K^204004) (product_cap hk)
  apply hstep.resolve_left
  intro hbad
  have hu' := hbad.trans (total_cap hk hqk hq)
  exact hc.not_ge (le_trans (by exact_mod_cast hu') hc')

end LogRank.Canopy
