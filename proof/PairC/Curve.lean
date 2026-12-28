module

public import PairC.Limits

/-! PAIR-CHARTS. A reusable punctured-parameter closure argument for moving coordinates. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

lemma via_puncture {E : Type*} [TopologicalSpace E] {S : Set E} {x : E}
    (f : ℝ → E) (hf : ContinuousAt f 0) (he : f 0 = x)
    (hs : ∀ᶠ t in 𝓝[≠] (0:ℝ), f t ∈ S) : x ∈ closure S := by
  subst x
  exact mem_closure_of_tendsto (hf.tendsto.mono_left nhdsWithin_le_nhds) hs

lemma at_nonzero : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin

lemma sq_curve {p : Base} {K : Six} (P : ℝ → Base) (Y : ℝ → Six)
    (hp : Continuous P) (hy : Continuous Y) (he : P 0 = p) (hk : Y 0 = K)
    (hs : ∀ t : ℝ, t ≠ 0 → Square (P t) (Y t)) : (p,K) ∈ closure squareGraph := by
  refine via_puncture (fun t => (P t,Y t)) (hp.prodMk hy).continuousAt (Prod.ext he hk) ?_
  filter_upwards [at_nonzero] with t ht
  exact hs t ht

end
end MultiplicationBudget.PairC
