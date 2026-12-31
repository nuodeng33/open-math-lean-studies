import SweepPathDistortion

namespace SweepPath
open Set PeriodPath StructureCompetition

variable {J ι : Type*} [Infinite J] [Countable J] [Fintype ι] [Nonempty ι]

theorem graph_conclusions (a : J → unitInterval → ι → UnitAddCircle)
    (z : unitInterval → ι → UnitAddCircle) (hz : Continuous z)
    (ha : ∀ j, Continuous (a j)) (sep : ∀ t, Function.Injective fun j => a j t)
    (sw : Sweeps a) (loops : ∀ j, a j 1 = a j 0) (loop : z 1 = z 0)
    (lift : J → unitInterval → ι → ℝ)
    (hlift : ∀ j t i, ((lift j t i) : UnitAddCircle) = z t i - a j t i)
    (hc : ∀ j i, Continuous fun t => lift j t i)
    (hd : ∀ j, lift j 1 ≠ lift j 0) :
    Dense (actual a) ∧ Dense (actual a)ᶜ ∧
    IsConnected (actual a) ∧ ¬ IsPathConnected (actual a) ∧
    (∀ j t, pathComponentIn (actual a) (t,a j t) = sheet a j) ∧
    (∀ (D : Type*) [TopologicalSpace D] (f : D → unitInterval × (ι → UnitAddCircle)),
       range f = actual a → openLocus f = ∅ ∧ stableCore f = ∅ ∧ robustLocus f = ∅) ∧
    (∀ k r, Offered z (recorded a) k r ↔ Feasible a z k r) ∧
    (∀ r, Offered z (recorded a) 1 r ↔ 1/2 ≤ r) ∧
    (∀ (D : Type*) [TopologicalSpace D] (f : D → unitInterval × (ι → UnitAddCircle)),
       Continuous f → range f ⊆ actual a → ∀ r, Offered z f 1 r → 1/2 ≤ r) ∧
    (∀ (X : Type*) [MetricSpace X] (f : unitInterval → X), Continuous f →
       ∀ (S : J → Set X) (r : ℝ), (∀ j t, |dist (z t) (a j t) - Metric.infDist (f t) (S j)| ≤ r) →
         1/4 ≤ r) ∧
    ∃ (f : unitInterval → ℝ) (S : J → Set ℝ), Continuous f ∧
      ∀ j t, |dist (z t) (a j t) - Metric.infDist (f t) (S j)| ≤ 1/4 := by
  obtain ⟨d,h,c,n,p,core⟩ := structure_of_graph a ha sep sw
  obtain ⟨w,b⟩ := winding_price a z ha sep loops loop lift hlift hc hd
  have hit (j : J) := exact_error z (a j) (lift j) (hlift j) (hc j) loop (loops j) (hd j)
  exact ⟨d,h,c,n,p,core,equality a z ha sep,w,b,
    fun _ _ f hf S _ good => cost_quarter a z sw hz hit f hf S good,
    attainable_quarter a z (fun _ _ => diameter _ _)⟩

end SweepPath
