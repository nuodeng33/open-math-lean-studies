module
public import StructureCompetition.Physical45.FiveExact
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45 Transition45 Polynomial PencilSelection
noncomputable section

/-- At this target no incidence point is lost on imposing the actual split guards. -/
theorem Incidence.five_strict {z : Marks45.Chart} (h : Incidence z fiveTarget) : Strict z := by
 refine ⟨h.roots,?_,?_⟩
 · intro v hv
   unfold armGuard
   rw [h.five_line hv]
   nlinarith [sq_nonneg (v-31/80)]
 · rw [h.shared]
   exact (pivot5 h.k).ne'

/-- Literal original central shape/target equations, with all three strict guards. -/
abbrev StrictPhysicalFiber := {z : Marks45.Chart // Strict z ∧ shape 0 z=centralShape ∧ model 0 z=nil fiveTarget}

theorem five_strict_exact : Finite StrictPhysicalFiber ∧ Nat.card StrictPhysicalFiber=10 := by
 let e : ChartFiber ≃ StrictPhysicalFiber :=
  { toFun := fun z => ⟨z.1,z.2.five_strict,((incidence_iff z.1 fiveTarget).mp z.2).2⟩
    invFun := fun z => ⟨z.1,(incidence_iff z.1 fiveTarget).mpr ⟨z.2.1.distinct,z.2.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
 exact ⟨by let _ := physical_five_exact.1;exact Finite.of_injective _ e.symm.injective,
    (Nat.card_congr e).symm.trans physical_five_exact.2⟩

/-- Each of those ten charts really gives a seven-product program for its
ordinary evaluation; this does not identify that evaluation with its nilpotent limit. -/
theorem five_program (z : StrictPhysicalFiber) (a b c τ : ℝ) :
 let t : ℝ[X] := X^4+C a*X^2+C b*X+C c
 let U : ℝ[X] := C τ*X
 Program initial 7 (seventh t U z.1) ∧ ∀ e ∈ early,output t U z.1+e ∈ seventh t U z.1 :=
 physical_program a b c τ z.2.1

#print axioms five_strict_exact
#print axioms five_program
end
end StructureCompetition.Physical45.Radial
