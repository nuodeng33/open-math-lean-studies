module

public import StructureCompetition.PencilSelection.SeedInfinity

/-!
# Two sign-changing windows for the quadratic test

PENCIL-SELECTION.md §1. The two centers are integer proposals at the
fixed precision. Each interval has radius 2^-60. Only the checked
signs and the intermediate value theorem are used for existence.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def lowerProposal : ℤ :=
  6429355643893884935629007824606515341448457347576262858910986558694

def upperProposal : ℤ :=
  9921046974000107014346243528250137805837987173666673240743107987069

def rootMargin : ℕ := 2^164

def rootWindow (m : ℤ) :=
  Set.Icc (jetScalar (m-rootMargin)) (jetScalar (m+rootMargin))

def rootMid (m : ℤ) : rootWindow m :=
  ⟨jetScalar m,by
    rw [rootWindow,Set.mem_Icc,jetScalar,jetScalar,jetScalar]
    constructor
    · exact div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega)) jetUnit_pos.le
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega)) jetUnit_pos.le⟩

def rootScalar {m : ℤ} (x : rootWindow m) : CheckedScalar :=
  aroundDyad m rootMargin x.val (by
    obtain ⟨hl,hu⟩ := x.property
    rw [jetScalar,Int.cast_sub,Int.cast_natCast,sub_div] at hl
    rw [jetScalar,Int.cast_add,Int.cast_natCast,add_div] at hu
    rw [jetScalar,abs_le]
    constructor <;> linarith)

def endpointTests (z : InBox) :=
  let D := checkedChart z
  (D.p (exactDyad (lowerProposal-rootMargin))).positive &&
  (D.p (exactDyad (lowerProposal+rootMargin))).negative &&
  (D.p (exactDyad (upperProposal-rootMargin))).negative &&
  (D.p (exactDyad (upperProposal+rootMargin))).positive

theorem endpoint_checked (z : InBox) : endpointTests z = true := by
  change endpointTests midSeed = true
  decide +kernel

theorem seed_brackets (z : InBox) :
    ∃ a : rootWindow lowerProposal, ∃ b : rootWindow upperProposal,
      ((seedChart z.val).fiber (seedPrefix z.val) a.val).p = 0 ∧
      ((seedChart z.val).fiber (seedPrefix z.val) b.val).p = 0 := by
  let f := fun t => ((seedChart z.val).fiber (seedPrefix z.val) t).p
  have hc : Continuous f := by unfold f Chart.fiber combineRows; fun_prop
  have h := endpoint_checked z
  simp only [endpointTests,Bool.and_eq_true] at h
  have hl : f (jetScalar (lowerProposal+rootMargin)) < 0 := CheckedScalar.neg h.1.1.2
  have hu : 0 < f (jetScalar (lowerProposal-rootMargin)) := CheckedScalar.pos h.1.1.1
  have hl' : f (jetScalar (upperProposal-rootMargin)) < 0 := CheckedScalar.neg h.1.2
  have hu' : 0 < f (jetScalar (upperProposal+rootMargin)) := CheckedScalar.pos h.2
  have he (m) : jetScalar (m-rootMargin) ≤ jetScalar (m+rootMargin) :=
    (rootMid m).property.1.trans (rootMid m).property.2
  obtain ⟨a,ha,h₁⟩ := intermediate_value_Icc' (he lowerProposal) hc.continuousOn ⟨hl.le,hu.le⟩
  obtain ⟨b,hb,h₂⟩ := intermediate_value_Icc (he upperProposal) hc.continuousOn ⟨hl'.le,hu'.le⟩
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,h₁,h₂⟩

end
end StructureCompetition.PencilSelection
