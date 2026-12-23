module

public import StructureCompetition.SevenMarks.TestHeads

/-!
# A projective count from a nonzero polynomial

SEVEN-MARK-BOUND-CHECK.md §1. Count only real positions, with a
single possible extra point at infinity. A genuine infinity spends
a further degree of each polynomial.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

open scoped Classical

variable {y : Curve} {p : ℝ[X]} {n : ℕ}

theorem Curve.count_finset (S : Finset ℝ) (h : ∀ t, y.marked t → t ∈ S) :
    y.positions.Finite ∧ y.positions.ncard ≤ S.card + if y.infinite then 1 else 0 := by
  classical
  let V := (some : ℝ → Option ℝ) '' (S:Set ℝ)
  have hf : V.Finite := S.finite_toSet.image _
  have hc : V.ncard ≤ S.card := by
    simpa only [Set.ncard_coe_finset] using
      (Set.ncard_image_le (f:=some) S.finite_toSet)
  split
  next hi =>
    have hu : y.positions ⊆ insert none V := by
      rintro (_|t) ht
      · exact Set.mem_insert _ _
      exact Set.mem_insert_of_mem _ ⟨t,h _ ht,rfl⟩
    exact ⟨(hf.insert _).subset hu,
      (Set.ncard_le_ncard hu (hf.insert _)).trans
        ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right hc _))⟩
  next hi =>
    have hu : y.positions ⊆ V := by
      rintro (_|t) ht
      · exact (hi ht).elim
      exact ⟨t,h _ ht,rfl⟩
    exact ⟨hf.subset hu,(Set.ncard_le_ncard hu hf).trans hc⟩

theorem Curve.count_test (hp : p ≠ 0) (roots : ∀ t, y.marked t → p.IsRoot t)
    (hl : p.natDegree ≤ n+1) (hs : y.infinite → p.natDegree ≤ n) :
    y.positions.Finite ∧ y.positions.ncard ≤ n+1 := by
  classical
  obtain ⟨hf,hc⟩ := Curve.count_finset (y:=y) p.roots.toFinset
    (fun t ht => Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (roots t ht)))
  refine ⟨hf,hc.trans ?_⟩
  have he := p.roots.toFinset_card_le.trans (card_roots' p)
  split
  · next h => exact Nat.add_le_add_right (he.trans (hs h)) _
  exact he.trans hl

theorem Curve.degree_bound (h : y.valid) (hi : y.c₆ ≠ 0) :
    y.positions.Finite ∧ y.positions.ncard ≤ 5 :=
  Curve.count_test (n:=4) hi (fun _ hm => (Curve.test_roots h hm).2.2)
    (Curve.degrees h).2.2 (fun he => (Curve.smaller h he).2.2)

end
end StructureCompetition.SevenMarks
