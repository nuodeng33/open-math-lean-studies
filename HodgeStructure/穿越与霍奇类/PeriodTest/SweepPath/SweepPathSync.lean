import SweepPathMenu
import SweepPathCore
import PeriodBetti

/-! The same set of output pairs may be parametrized in any way. -/
namespace SweepPath
open Set PeriodPath StructureCompetition
variable {J ι : Type*} [Fintype ι] [Countable J]
    (a : J → unitInterval → ι → UnitAddCircle) (z : unitInterval → ι → UnitAddCircle)

omit [Countable J] in
theorem singleton_iff [Nonempty J] (hit : ∀ j, ∃ t, dist (z t) (a j t) = 1/2)
    (r : ℝ) : Feasible a z 1 r ↔ 1/2 ≤ r := by
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨t,ht⟩ := hit (j 0)
    obtain ⟨i,hi⟩ := h t
    rw [Subsingleton.elim i 0,ht] at hi
    exact hi
  · intro h
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    exact ⟨fun _ => j, fun t => ⟨0,(diameter _ _).trans h⟩⟩

theorem winding_price [Nonempty J] (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t)
    (loops : ∀ j, a j 1 = a j 0) (loop : z 1 = z 0)
    (lift : J → unitInterval → ι → ℝ)
    (hlift : ∀ j t i, ((lift j t i) : UnitAddCircle) = z t i - a j t i)
    (hc : ∀ j i, Continuous fun t => lift j t i)
    (hd : ∀ j, lift j 1 ≠ lift j 0) :
    (∀ r, Offered z (recorded a) 1 r ↔ 1/2 ≤ r) ∧
    ∀ (D : Type*) [TopologicalSpace D] (f : D → unitInterval × (ι → UnitAddCircle)),
       Continuous f → range f ⊆ actual a → ∀ r, Offered z f 1 r → 1/2 ≤ r := by
  have hh := singleton_iff a z (fun j =>
    exact_error z (a j) (lift j) (hlift j) (hc j) loop (loops j) (hd j))
  constructor
  · intro r
    exact (equality a z ha sep 1 r).trans (hh r)
  · intro D _ f hf hr r h
    exact (hh r).mp (lower a z f ha sep hf hr h)

variable [Infinite J] [Nonempty ι]

omit [Fintype ι] in
theorem structure_of_graph (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t) (sw : Sweeps a) :
    Dense (actual a) ∧ Dense (actual a)ᶜ ∧
    IsConnected (actual a) ∧ ¬ IsPathConnected (actual a) ∧
    (∀ j t, pathComponentIn (actual a) (t,a j t) = sheet a j) ∧
    (∀ (D : Type*) [TopologicalSpace D] (f : D → unitInterval × (ι → UnitAddCircle)),
       range f = actual a → openLocus f = ∅ ∧ stableCore f = ∅ ∧ robustLocus f = ∅) := by
  exact ⟨dense_graph a sw,holes a,connected_graph a ha sw,fails_path a ha sep,
     components a ha sep,fun _ _ f h => every_model a sw f h⟩

end SweepPath
