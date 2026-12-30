module

public import LogRank.ReadoutBounds

/-! Pass the two capacity inequalities to the actual minimax error, including nonattained infima. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Readout

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StructureCompetition
variable {X Y I J K : Type} {r k d n m j : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ}

open Filter Topology

private theorem boundary (h : t ≤ 1/2) (g : ℝ → ℝ) (hc : Continuous g)
    (hh : ∀ s, t < s → s ≤ 1/2 → g s ≤ 0) (hz : g (1/2) ≤ 0) :
    g t ≤ 0 := by
  rcases h.eq_or_lt with h|h
  · rwa [h]
  have hi : ∀ᶠ s in 𝓝[>] t, g s ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds h)] with s hs hs'
    exact hh s hs (le_of_lt hs')
  exact le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi t) (x := t)) hi

variable [Fintype X] [Fintype Y] [Nonempty X]

theorem capacity (f : X → Y → Bool) (ha : 16 ≤ a) (hb : 2 ≤ b) (hj : 1 ≤ j) :
    let t := cost f a b j
    factor a t * (gap f j)^2 ≤ 4*((commMatrix f).rank:ℝ)*log (b+1) ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      factor a t * gap f j ≤ (commMatrix f).rank * (factor a t*θ) +
        2*log (1/θ)*log (b+1) := by
  intro t
  have he : 1 ≤ a := by linarith
  have hn := nonnegative f he hb hj
  have hh := half f he hb hj
  have hz : factor a (1/2) = 0 := by norm_num [factor]
  have hl := log_nonneg (by linarith : 1 ≤ b+1)
  have h₀ : 0 ≤ 4*((commMatrix f).rank:ℝ)*log (b+1) := by positivity
  constructor
  · apply sub_nonpos.mp
    apply boundary hh (fun s => factor a s * gap f j ^ 2 -
      4*((commMatrix f).rank:ℝ)*log (b+1)) (by unfold factor; fun_prop)
    · intro s hs hu
      rcases hu.eq_or_lt with heq|hlt
      · rw [heq,hz,zero_mul,zero_sub]
        exact neg_nonpos.mpr h₀
      exact sub_nonpos.mpr (lower f ha hb hj (hn.trans hs.le) hlt hs).1
    rw [hz,zero_mul,zero_sub]
    exact neg_nonpos.mpr h₀
  intro θ hθ hθ'
  have ht := log_nonneg ((one_le_div hθ).mpr hθ')
  have hp : 0 ≤ 2*log (1/θ)*log (b+1) := by positivity
  apply sub_nonpos.mp
  apply boundary hh (fun s => factor a s * gap f j -
    ((commMatrix f).rank * (factor a s*θ) + 2*log (1/θ)*log (b+1)))
    (by unfold factor; fun_prop)
  · intro s hs hu
    rcases hu.eq_or_lt with heq|hlt
    · rw [heq,hz]
      simpa using hp
    exact sub_nonpos.mpr ((lower f ha hb hj (hn.trans hs.le) hlt hs).2 θ hθ hθ')
  rw [hz]
  simpa using hp

end LogRank.Readout
