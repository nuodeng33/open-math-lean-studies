module

public import StructureCompetition.SevenMarks.UsableList

/-!
# Global bounds on unordered markings and pairs

SEVEN-MARK-BOUND-CHECK.md §§1–2. The potentially infinite marking
set is separate from the set with trivial vertical kernel. Partners
may vary with the chosen mark.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

open scoped Classical

variable {y : Curve}

theorem Curve.marking_bound (h : y.valid) (hf : y.markings.Finite) :
    y.markings.ncard ≤ 7 := by
  rw [Set.ncard_eq_toFinset_card _ hf]
  have hs : y.listed hf.toFinset :=
    ⟨_,y.finite_control hf,by rw [Set.Finite.coe_toFinset]⟩
  by_cases hi : y.identical
  · have hp : y.positions.Finite := by rw [← y.projection];exact hf.image _
    exact (hs.six h hi hp).trans (by decide)
  exact hs.seven h hi

theorem Curve.usable_finite (h : y.valid) : y.usable.Finite := by
  by_contra hi
  obtain ⟨S,sub,card⟩ := Set.Infinite.exists_subset_card_eq hi 8
  have := Curve.usable_list h sub
  omega

theorem Curve.usable_bound (h : y.valid) : y.usable.ncard ≤ 7 := by
  rw [Set.ncard_eq_toFinset_card _ (Curve.usable_finite h)]
  exact Curve.usable_list h (by rw [Set.Finite.coe_toFinset])

def Curve.pairs (y : Curve) : Set (Set Marking) :=
  {S | S ⊆ y.usable ∧ S.ncard = 2 ∧ Set.InjOn Prod.fst S}

theorem Curve.pair_bound (h : y.valid) :
    y.pairs.Finite ∧ y.pairs.ncard ≤ 21 := by
  have hf := Curve.usable_finite h
  have sub : y.pairs ⊆ {S ⊆ y.usable | S.ncard = 2} :=
    fun _ hm => ⟨hm.1,hm.2.1⟩
  have fin : {S ⊆ y.usable | S.ncard = 2}.Finite :=
    hf.powerset.subset (fun _ hm => hm.1)
  refine ⟨fin.subset sub,(Set.ncard_le_ncard sub fin).trans ?_⟩
  rw [Set.ncard_powerset_ncard hf 2]
  exact (Nat.choose_le_choose 2 (Curve.usable_bound h)).trans (by decide)

end
end StructureCompetition.SevenMarks
