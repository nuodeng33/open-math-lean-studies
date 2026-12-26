import PrefixTenBound
import PrefixFloors
import PrefixCanonical
import PrefixTailBridge

open Polynomial Set Filter Topology
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.AlgebraicBoundary
open MultiplicationBudget.DropUnion
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open scoped Matrix.Norms.Elementwise

set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom
noncomputable section

variable {m r h j n b : ℕ} {V : Space ℝ} {A : Set CutMat} {p : ℝ[X]}

theorem two_parameters_no_open (A : Set CutMat) (hA : Semi (fun P => P∈A)) (hd : dimension A ≤ 2) :
    (30≤r → interior (familyOutputs A 6 r)=∅) ∧
    (42≤r → interior (familyOutputs A 7 r)=∅) ∧
    (55≤r → interior (familyOutputs A 8 r)=∅) ∧
    (70≤r → interior (familyOutputs A 9 r)=∅) ∧
    (85≤r → interior (familyOutputs A 10 r)=∅) := by
  obtain ⟨v6,v7,v8,v9,v10⟩ := lower_at_real_floors
  have bound {m L h:ℕ} (lo : RequiredDimension m L h) (high : 2<h) (hr : L≤r) :
      interior (familyOutputs A m r)=∅ := by
    by_contra hn
    exact high.not_ge ((lo r hr _ hA (Set.ne_empty_iff_nonempty.mp hn)).trans hd)
  exact ⟨bound v6 (by decide),bound v7 (by decide),bound v8 (by decide),
    bound v9 (by decide),bound v10 (by decide)⟩

/-- Even the closures of the actual images of two-dimensional menus have empty
interior throughout the printed ranges. In particular no menu is dense. -/
theorem two_parameters_nowhere_dense (A : Set CutMat) (hA : Semi (fun P => P∈A)) (hd : dimension A ≤ 2) :
    (30≤r → interior (closure (familyOutputs A 6 r))=∅) ∧
    (42≤r → interior (closure (familyOutputs A 7 r))=∅) ∧
    (55≤r → interior (closure (familyOutputs A 8 r))=∅) ∧
    (70≤r → interior (closure (familyOutputs A 9 r))=∅) ∧
    (85≤r → interior (closure (familyOutputs A 10 r))=∅) := by
  obtain ⟨a,b,c,d,e⟩ := two_parameters_no_open (r:=r) A hA hd
  exact ⟨fun h => family_empty_closure_interior hA (by omega) (a h),
    fun h => family_empty_closure_interior hA (by omega) (b h),
    fun h => family_empty_closure_interior hA (by omega) (c h),
    fun h => family_empty_closure_interior hA (by omega) (d h),
    fun h => family_empty_closure_interior hA (by omega) (e h)⟩

#print axioms D_ten_le88
#print axioms D_seven_le44
#print axioms lower_at_algebraic_floors
#print axioms lower_at_real_floors
#print axioms two_parameters_nowhere_dense
end
end MF25.PrefixFreedom
