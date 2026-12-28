module

public import StructureCompetition.SevenMarks.AxialPaths

/-!
# Counting all finite lists of rigid markings

SEVEN-MARK-BOUND-CHECK.md §2. If all tests vanish identically,
finite rigid markings are confined to the roots of one nonzero
quadratic. For the uniform bound it suffices to charge one extra
marking at infinity.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

open scoped Classical

variable {S : Finset Marking} {y : Curve}

theorem Curve.one_row (h : y.valid) (hi : y.identical) :
    ∃ i : Fin 6, y.row i ≠ 0 ∧
      ∀ t z, (some t,z) ∈ y.usable → y.atRow t i = 0 := by
  have f (t : ℝ) (z : Quad) (hm : (some t,z) ∈ y.usable) :
      y.atRow t 1 = 0 ∧ y.atRow t 2 = 0 := Curve.ratio_zero h hi hm.1.1 hm.1.2 hm.2
  by_cases ha : y.row 1 = 0
  · by_cases hb : y.row 2 = 0
    · exact ⟨0,(Curve.monic h).1.ne_zero,fun _ _ hm =>
        Curve.axis_zero h hi ⟨ha,hb⟩ hm.1.1 hm.1.2 hm.2⟩
    exact ⟨2,hb,fun t z hm => (f t z hm).2⟩
  exact ⟨1,ha,fun t z hm => (f t z hm).1⟩

theorem Curve.five_identical (h : y.valid) (hi : y.identical) (hS : (S:Set Marking) ⊆ y.usable) :
    S.card ≤ 5 := by
  have hs : y.listed S := ⟨_,y.regular_control,hS⟩
  obtain ⟨i,hp,hr⟩ := Curve.one_row h hi
  have he (t : ℝ) (ht : (layer S (some t)).Nonempty) : t ∈ (y.row i).roots.toFinset := by
    obtain ⟨m,hm⟩ := ht
    obtain ⟨hx,hq⟩ := Finset.mem_filter.mp hm
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hp).mpr
    rw [IsRoot,y.evaluate]
    exact hr t m.2 (by rw [← hq];exact hS hx)
  rw [layer_sum he]
  have hb := (y.row i).roots.toFinset_card_le.trans
    ((card_roots' _).trans (y.leading i).bound)
  apply (Nat.add_le_add hs.infty (Finset.sum_le_sum (fun t _ => hs.bound h t))).trans
  rw [Finset.sum_const,smul_eq_mul]
  omega

theorem Curve.usable_list (h : y.valid) (hS : (S:Set Marking) ⊆ y.usable) : S.card ≤ 7 := by
  by_cases hi : y.identical
  · exact (Curve.five_identical h hi hS).trans (by decide)
  have hs : y.listed S := ⟨_,y.regular_control,hS⟩
  exact hs.seven h hi

end
end StructureCompetition.SevenMarks
