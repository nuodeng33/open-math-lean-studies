module

public import Chapter10FiveCentre
public import Mathlib.Data.Fin.Tuple.Sort

/-! Exact criterion for the remaining comparison of the projected radial
speeds. All point and vector data are defined by the original fibre. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction

open Transition45
noncomputable section

def actualSpeed (d : Cubic) (z : StrictPhysicalFiber) : ℝ :=
  ‖(actualVelocity d z).1‖

theorem simultaneous_order (d : Cubic) :
    (∃ e : Fin 10 ≃ StrictPhysicalFiber,
      Centre fiveTarget (pointFive ∘ e) ∧
      Motion (pointFive ∘ e) d (actualVelocity d ∘ e)) ↔
    d 9 = 0 ∧ (∀ z, 0 < actualSpeed d z) ∧ Function.Injective (actualSpeed d) := by
  constructor
  · rintro ⟨e, _, hm⟩
    refine ⟨hm.last, ?_, ?_⟩
    · intro z
      obtain ⟨i, rfl⟩ := e.surjective z
      exact hm.positive i
    · intro z z' h
      obtain ⟨i, rfl⟩ := e.surjective z
      obtain ⟨j, rfl⟩ := e.surjective z'
      exact congrArg e (hm.ordered.injective h)
  · rintro ⟨hd, hp, hi⟩
    let v : Fin 10 → ℝ := actualSpeed d ∘ numberFive
    let e := (Tuple.sort v).trans numberFive
    refine ⟨e, centres_in_order e, hd, ?_, fun i => hp (e i), ?_⟩
    · intro i
      exact (velocity_iff d (e i) (actualVelocity d (e i))).mpr rfl
    · exact (Tuple.monotone_sort v).strictMono_of_injective
        ((hi.comp numberFive.injective).comp (Tuple.sort v).injective)

#print axioms simultaneous_order
end
end StructureCompetition.Physical45.Radial.FiveReduction
