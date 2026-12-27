module
public import StructureCompetition.Physical45.FiveImplicit
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45
noncomputable section
def FiniteGate : Prop := ∀ a∈scaleClasses,∀ b∈markClasses,∀ c∈markClasses,b≠c→(Jmod a b c).det≠0

/-- A single finite set of characteristic-2917 identities suffices for the local
analytic branch at every one of the ten actual legal, exhaustive programs. -/
theorem all_ten_branches_of_finite (gate:FiniteGate) (v:Cubic) :
 Nat.card StrictPhysicalFiber=10 ∧ ∀ z : StrictPhysicalFiber,
   ∃ s : ℝ→Normal, AnalyticAt ℝ s 0 ∧ Branch (system v) (nil fiveTarget) 0 (unchart z.1) s := by
 refine ⟨five_strict_exact.2,?_⟩
 intro z
 have h : Incidence z.1 fiveTarget := (incidence_iff z.1 fiveTarget).mpr ⟨z.2.1.distinct,z.2.2⟩
 obtain ⟨k,hk⟩:= real_pivot_exists
 let p:=minus z.1
 let q:=plus z.1
 have lt : p<q := position_order h.roots
 have hp : marks5 p=0 := (h.five_position ((position_roots h.roots.le).mpr (Or.inr rfl))).1
 have hq : marks5 q=0 := (h.five_position ((position_roots h.roots.le).mpr (Or.inl rfl))).1
 have h2 := pair_incidence hk lt hp hq
 have r := pair_positions (k:=k) lt
 have eq := h.five_identified h2 r.1.symm r.2.symm
 have bn := physical_pair_branch hk hp hq lt (specialize_physical_jacobian gate hk hp hq lt.ne) v
 rw [eq];exact bn
#print axioms all_ten_branches_of_finite
end
end StructureCompetition.Physical45.Radial.FiveReduction
