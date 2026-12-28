import OrbitTableAssembly
import OrbitMiddleFinal20
import OrbitMiddleFinal32
import OrbitOpenFinal34
import OrbitOpenFinal56

/-! The two complete affine-orbit examples with no hypotheses. -/

namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000


theorem affine_orbit_examples : Counterexamples :=
  counterexamples_of Degree20.exact_middle Degree32.exact_middle
    Degree34.open_image Degree56.open_image

/-- The last density maxima exist and are bounded above. Their exact
values are unnecessary for the strict comparisons. -/
theorem affine_orbit_table :
    (D double 0, D double 1, D double 2) = (6,20,34) ∧
    (d double 0, d double 1) = (4,20) ∧
    IsGreatest (denseDegrees double 2) (d double 2) ∧
    20 ≤ d double 2 ∧ d double 2 ≤ 34 ∧
    (D single 0, D single 1, D single 2) = (8,32,56) ∧
    (d single 0, d single 1) = (7,32) ∧
    IsGreatest (denseDegrees single 2) (d single 2) ∧
    32 ≤ d single 2 ∧ d single 2 ≤ 56 ∧
    double 1 20 = domain 20 ∧ single 1 32 = domain 32 := by
  have h := affine_orbit_examples
  obtain ⟨z,u,v,a,b,m,n,_⟩ := h.both_degrees
  obtain ⟨z',u',v',a',b',m',n',_⟩ := h.one_degrees
  exact ⟨by rw [z,u,v],by rw [a,b],h.both.two_dense,m,n,
    by rw [z',u',v'],by rw [a',b'],h.one.two_dense,m',n',
    h.both.middle_exact,h.one.middle_exact⟩

theorem affine_orbit_strict :
    D double 0 + D double 2 = 2 * D double 1 ∧
    D single 0 + D single 2 = 2 * D single 1 ∧
    d double 0 + 34 < 2 * d double 1 ∧
    d single 0 + 56 < 2 * d single 1 ∧
    d double 0 + d double 2 < 2 * d double 1 ∧
    d single 0 + d single 2 < 2 * d single 1 := by
  have h := affine_orbit_examples
  obtain ⟨_,_,_,_,_,_,_,l,k,_⟩ := h.both_degrees
  obtain ⟨_,_,_,_,_,_,_,l',k',_⟩ := h.one_degrees
  exact ⟨l,l',k,k',h.strict⟩

theorem forced_change : Switch := affine_orbit_examples.change

theorem middle_real_targets :
    (∀ p : ℝ[X], p.natDegree = 20 → reach spaceA 1 p ∧ line initial 7 p) ∧
    (∀ p : ℝ[X], p.natDegree = 32 → reach spaceS 1 p ∧ line initial 13 p) :=
  ⟨affine_orbit_examples.exact20,affine_orbit_examples.exact32⟩

#print axioms affine_orbit_examples
#print axioms affine_orbit_table
#print axioms affine_orbit_strict
#print axioms forced_change
#print axioms middle_real_targets

end
end MF25.FullOrbit
