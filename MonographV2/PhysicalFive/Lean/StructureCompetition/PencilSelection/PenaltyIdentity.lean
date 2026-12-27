module

public import StructureCompetition.PencilSelection.GuardedDensity

/-!
# Exact factor-distance formula for the closed two-position chart

PAIR-OBSTRUCTION.md (10). Any class of guarded weak pairs
containing the genuine guarded two-position pairs gives the
same infimum. In particular the nonzero prefix residue may be
required, and one may also insist on a true product direction.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def restrictedCosts (R : RawPencil → Prop) (v : Ambient) : Set ℝ :=
  {c | ∃ Q : RawPencil, R Q ∧ ∃ z ∈ Q.old,
    dist v (coefficients (Q.f*Q.g+z)) + pairPenalty Q z = c}

def hasMark (Q : RawPencil) : Prop := Q.P.h ≠ 0 ∧ ∃ s, mark Q.P Q.F Q.G s

variable {R : RawPencil → Prop}

theorem restrictedCosts_sub (R : RawPencil → Prop) (v : Ambient) :
    restrictedCosts R v ⊆ weakCosts v := by
  rintro c ⟨Q,_,z,hz,he⟩
  exact ⟨Q,z,hz,he⟩

theorem guarded_zero_cost (hr : ∀ Q, GuardedMarks Q → R Q) (v : Ambient)
    {w : Ambient} (hw : w ∈ guardedImage) : dist v w ∈ restrictedCosts R v := by
  obtain ⟨Q,h,z,hz,rfl⟩ := hw
  exact ⟨Q,hr Q h,z,hz,by rw [h.zero z,add_zero]⟩

theorem restricted_penalty (hr : ∀ Q, GuardedMarks Q → R Q) (v : Ambient) :
    markedCost v = sInf (restrictedCosts R v) := by
  have hl : markedCost v ∈ lowerBounds (restrictedCosts R v) :=
    fun _ hc => weakCosts_lower v (restrictedCosts_sub _ _ hc)
  obtain ⟨w,hw⟩ := guarded_nonempty
  have hn : (restrictedCosts R v).Nonempty := ⟨_,guarded_zero_cost hr v hw⟩
  refine le_antisymm (le_csInf hn hl) ?_
  rw [markedCost,marked_guarded_equal,Metric.infDist_closure,Metric.le_infDist guarded_nonempty]
  exact fun _ he => csInf_le ⟨_,hl⟩ (guarded_zero_cost hr v he)

theorem penalty_identity (v : Ambient) :
    Metric.infDist v (closure markedImage) =
      sInf {c | ∃ Q : RawPencil, Q.P.h ≠ 0 ∧ ∃ z ∈ Q.old,
        dist v (coefficients (Q.f*Q.g+z)) +
          comparisonFactor (packed Q.f Q.g)*(1+‖coefficients z‖)*rho24 Q.f Q.g = c} :=
  restricted_penalty (R := fun Q => Q.P.h ≠ 0) (fun _ h => h.1) v

theorem penalty_one_mark (v : Ambient) :
    markedCost v = sInf (restrictedCosts hasMark v) := by
  apply restricted_penalty
  rintro Q ⟨hh,s,_,_,_,hs,_⟩
  exact ⟨hh,s,hs⟩

theorem weakPrice_eq (v : Ambient) : weakPrice v = markedCost v := by
  have he := restricted_penalty (R := fun _ => True) (fun _ _ => trivial) v
  simpa only [restrictedCosts,true_and,weakPrice,weakCosts] using he.symm

end
end StructureCompetition.PencilSelection
