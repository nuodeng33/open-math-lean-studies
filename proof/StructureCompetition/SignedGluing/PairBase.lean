module

public import StructureCompetition.SignedGluing.SmoothColumns

/-!
# The two-readout prefix as a smooth coefficient function

SIGNED-GLUING.md §3. In the competing pair the lower readout is
a twenty. Recover the prefix from the normalized pair, with no octic
readout among the two given inputs.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def secondTrial (x : TrialSpace) := trialSecond (upper x) (lower x)
def pairTable (x : TrialSpace) := recoveredTable (trialTop x) (secondTrial x)
def pairBase (x : TrialSpace) := (pairTable x).representative
def PairWindow (x : TrialSpace) := Pivotal (upper x) (lower x) ∧ (pairTable x).res ≠ 0

variable {x : TrialSpace}

theorem pairTable_columns (h : Pivotal (upper x) (lower x)) :
    TrialRows x (fun y => recoveredH (trialTop y) (secondTrial y)) ∧
      TrialRows x (fun y => recoveredT (trialTop y) (secondTrial y)) :=
  h.first_rule.recovered h.second_rule

theorem pair_res (h : Pivotal (upper x) (lower x)) :
    TrialScalar x (fun y => (pairTable y).res) := by
  obtain ⟨ho,ht⟩ := pairTable_columns h
  have d := (ht 10).sub (ho 6)
  have e := (ht 9).sub (ho 5)
  exact (((ho 3).sub ((ho 6).mul e)).sub ((ho 5).mul d)).add (((TrialScalar.const 2).mul d).mul e)

theorem PairWindow.smooth (h : PairWindow x) : SmoothPrefix x pairBase := by
  obtain ⟨ho,ht⟩ := pairTable_columns h.1
  have u := ho 6
  have v := ho 5
  have w := ho 3
  have d := (ht 10).sub u
  have e := (ht 9).sub v
  have m := ((ht 5).sub (w.mul d)).add ((u.mul v).mul d)
  have n := ((ht 6).sub (v.mul e)).add ((u.pow 2).mul d)
  have a := (((d.mul m).add (e.mul n)).sub ((u.mul d).mul w)).sub (ht 3)
  have b := a.div (pair_res h.1) h.2
  have j := n.sub ((d.sub u).mul b)
  have k := m.sub ((e.sub v).mul b)
  exact ⟨d.smooth,e.smooth,u.smooth,v.smooth,b.smooth,w.smooth,j.smooth,k.smooth⟩

theorem PairWindow.near (h : PairWindow x) : ∀ᶠ y in 𝓝 x, PairWindow y :=
  h.1.nearby.and ((pair_res h.1).smooth.continuousAt.eventually_ne h.2)

theorem PairWindow.unit (h : PairWindow x) {L : Retract} (hl : compression L (pairBase x) = 1) :
    ∀ᶠ y in 𝓝 x, IsUnit (compression L (pairBase y)) := by
  have hu : IsUnit (compression L (pairBase x)) := hl.symm ▸ isUnit_one
  exact (h.smooth.compress L).continuousAt.tendsto.eventually (Units.isOpen.mem_nhds hu)

end
end StructureCompetition.SignedGluing
