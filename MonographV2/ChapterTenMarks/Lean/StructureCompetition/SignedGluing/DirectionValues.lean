module

public import StructureCompetition.SignedGluing.ExampleUpper

/-!
# The invariant factors at both target positions

SIGNED-GLUING.md §3. Using full coordinates keeps the denominator
ij−2pz near one. Its exact value is 1+2cr² for the prescribed
endpoint parameter c.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def denomAt (r c : ℝ) := 1+2*c*r^2

def invariantFactors (h r c : ℝ) :=
  (r/denomAt r c,(3/4+2*c)*r - 3/2*h*(r/denomAt r c))

theorem left_factors (h r a : ℝ) :
    factors (1,1,h) (leftSix r a) = invariantFactors h r a := by
  have hd : denominator (leftSix r a) = denomAt r a := by
    simp [denominator,leftSix,denomAt]
    ring
  simp only [factors,ratio,hd,invariantFactors]
  simp [residual,leftSix]
  ring_nf

theorem right_factors (h r b : ℝ) :
    factors (1,1,h) (rightSix r b) = invariantFactors h r b := by
  have hd : denominator (rightSix r b) = denomAt r b := by
    simp [denominator,rightSix,denomAt]
    ring
  simp only [factors,ratio,hd,invariantFactors]
  simp [residual,rightSix]
  ring_nf

theorem endpoint_values (r a b : ℝ) :
    value (signedPanel r a b) (-1) = invariantFactors (1/2+a*r^2) r a ∧
    value (signedPanel r a b) 1 = invariantFactors (1/2+a*r^2) r b := by
  have hi : (signedPanel r a b).1 = (1,1,1/2+a*r^2) := by
    rw [signedPanel,example_panel]
  have hl : arcRows (signedPanel r a b) (-1) = leftSix r a := left_six r a b a
  have hr : arcRows (signedPanel r a b) 1 = rightSix r b := right_six r a b a
  rw [value,value,hi,hl,hr,left_factors,right_factors]
  exact ⟨rfl,rfl⟩

end
end StructureCompetition.SignedGluing
