module

public import StructureCompetition.Intrinsic.VertexGuards
public import Mathlib.Order.Preorder.Finite

/-! The greatest positive vertex is exactly the one detected by a vanishing upper sum. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Marked
open RealProjection SemiGeometry Metric
open scoped Classical
variable {V : Type} [Fintype V] [PartialOrder V]
  {x y : V → ℝ} {K : Set (V → ℝ)} {D : Set V}

omit [PartialOrder V] in
lemma normalized.bound (h : normalized x) (i : V) : x i ≤ 1 :=
  (Finset.single_le_sum (f := x) (fun j _ => h.1 j) (Finset.mem_univ i)).trans_eq h.2

omit [PartialOrder V] in
lemma normalized.trim_eq (h : normalized x) (i : V) : trim (x i) = x i := by
  rw [trim,max_eq_right (h.1 i),min_eq_right (h.bound i)]

omit [PartialOrder V] in
lemma normalized.nonempty (h : normalized x) : (support x).Nonempty := by
  by_contra none
  have hz (i : V) : x i = 0 :=
    le_antisymm (le_of_not_gt (fun pos => none ⟨i,pos⟩)) (h.1 i)
  have eq := h.2
  simp [hz] at eq

lemma top_vertex (h : normalized x)
    (hc : ∀ i ∈ support x, ∀ j ∈ support x, i ≤ j ∨ j ≤ i) :
    ∃ i, IsGreatest (support x) i := by
  obtain ⟨i,hi,maximal⟩ := (Set.toFinite _).exists_maximal h.nonempty
  exact ⟨i,hi,fun j hj => (hc j hj i hi).elim id (maximal hj)⟩

lemma above_zero (h : normalized x) {i : V} (hi : IsGreatest (support x) i) :
    above i x = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  have lt := (Finset.mem_filter.mp hj).2
  rw [h.trim_eq]
  exact le_antisymm (le_of_not_gt fun pos => lt.not_ge (hi.2 pos)) (h.1 j)

lemma above_positive (h : normalized x) {i j : V} (lt : i < j) (hj : j ∈ support x) :
    0 < above i x := by
  have mem : j ∈ higher i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩
  exact lt_of_lt_of_le (show 0 < trim (x j) from by rw [h.trim_eq];exact hj)
    (Finset.single_le_sum (f := fun t => trim (x t)) (fun t _ => by rw [h.trim_eq];exact h.1 t) mem)

lemma condition (h : normalized x) {i : V} (hi : IsGreatest (support x) i) :
    (∀ j ∉ D, above j x = 0 → trim (x j) = 0) ↔ i ∈ D := by
  constructor
  · intro ok
    by_contra bad
    have hz := ok i bad (above_zero h hi)
    rw [h.trim_eq] at hz
    exact (show 0 < x i from hi.1).ne' hz
  intro good j bad hz
  rw [h.trim_eq]
  refine le_antisymm (le_of_not_gt fun pos => ?_) (h.1 j)
  have lt := lt_of_le_of_ne (hi.2 pos) (fun he => bad (he.symm ▸ good))
  exact (above_positive h lt hi.1).ne' hz

end Marked

end
end StructureCompetition.Intrinsic
