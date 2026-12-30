import KSFullRatDeck

namespace KSGram
open KSFull KSTorus Filter Topology
open scoped Manifold ContDiff
noncomputable section

theorem overlapOpen (P : M32) (i j : Base) : IsOpen (overlap P i j) :=
  (P.chart i).open_source.inter (P.chart j).open_source

theorem localTransition (P : M32) (i j : Base) {x : Base} (h : x ∈ overlap P i j) :
    ∀ᶠ y in 𝓝 x, P.chart j y = P.chart j x + (P.chart i y - P.chart i x) := by
  have a : P.exp (P.chart i x) ∈ (P.chart j).source := by
    rw [charts P i h.1]; exact h.2
  have v := (P.chart i).continuousAt h.1
  filter_upwards [v.eventually (P.transition a),(P.chart i).open_source.mem_nhds h.1] with y hy e
  rwa [charts P i e,charts P i h.1] at hy

theorem shiftLocal (P : M32) (i j : Base) {x : Base} (h : x ∈ overlap P i j) :
    ∀ᶠ y in 𝓝 x, shift P i j y = shift P i j x := by
  filter_upwards [localTransition P i j h,(overlapOpen P i j).mem_nhds h] with y hy e
  apply deckInjective P
  rw [shiftChart P i j e,shiftChart P i j h,hy]
  abel

theorem chartAnalytic (P : M32) (i : Base) {x : Base} (h : x ∈ (P.chart i).source) :
    ContMDiffAt 𝓘(ℂ,P.Space) 𝓘(ℂ,P.Space) ω (P.chart i) x :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas i) h

theorem analyticOverlap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : M32) (f : Lattice → P.Space → F) (hf : ∀ m, ContDiff ℂ ω (f m))
    (i j : Base) : ContMDiffOn 𝓘(ℂ,P.Space) 𝓘(ℂ,F) ω
      (fun x => f (shift P i j x) (P.chart i x)) (overlap P i j) := by
  intro x h
  apply ContMDiffAt.contMDiffWithinAt
  have p := (hf (shift P i j x)).contMDiff.contMDiffAt.comp x (chartAnalytic P i h.1)
  apply p.congr_of_eventuallyEq
  filter_upwards [shiftLocal P i j h] with y hy
  simp only [hy,Function.comp_apply]

end
end KSGram
