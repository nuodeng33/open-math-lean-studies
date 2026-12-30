module

public import LogRank.TileHalfBase
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.SetTheory.Cardinal.Finite

/-! A new residue doubles the number of distinct subset sums. The largest
index of a putative relation would have been marked as redundant. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {G : Type} [AddCommGroup G]

/-- An index whose value can be cancelled using only earlier indices. -/
def earlier (v : Fin n → G) (i : Fin n) : Prop :=
  ∃ s : Finset (Fin n), (∀ j ∈ s, j < i) ∧ v i + ∑ j ∈ s, v j = 0

def pivots (v : Fin n → G) : Finset (Fin n) :=
  univ.filter (fun i => ¬ earlier v i)

private theorem pivot_sum {v : Fin n → G} {s : Finset (Fin n)}
    (hs : s ⊆ pivots v) (hz : ∑ i ∈ s, v i = 0) : s = ∅ := by
  by_contra h
  have hne := Finset.ne_empty_iff_nonempty.mp h
  let i := s.max' hne
  have hi : i ∈ s := max'_mem _ _
  apply (mem_filter.mp (hs hi)).2
  refine ⟨s.erase i,?_,(s.add_sum_erase v hi).trans hz⟩
  intro j hj
  obtain ⟨hne',hj'⟩ := mem_erase.mp hj
  exact lt_of_le_of_ne (le_max' _ _ hj') hne'

private theorem sums_unique (hG : ∀ a : G, a+a = 0) {v : Fin n → G}
    {s t : Finset (Fin n)} (hs : s ⊆ pivots v) (ht : t ⊆ pivots v)
    (he : ∑ i ∈ s, v i = ∑ i ∈ t, v i) : s = t := by
  have hd : Disjoint (s \ t) (t \ s) := by
    exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  have hz : ∑ i ∈ (s \ t) ∪ (t \ s), v i = 0 := by
    rw [sum_union hd,sum_sdiff_eq_sum_sdiff_iff.mpr he,hG]
  have hp := pivot_sum (union_subset (sdiff_subset.trans hs) (sdiff_subset.trans ht)) hz
  ext i
  have hi : i ∉ (s \ t) ∪ (t \ s) := by rw [hp]; simp
  simp only [mem_union,mem_sdiff] at hi
  tauto

theorem pivots_bound [Fintype G] (hG : ∀ a : G, a+a = 0)
    (U : AddSubgroup G) {v : Fin n → G} (hv : ∀ i, v i ∈ U) :
    2^(pivots v).card ≤ Nat.card U := by
  let S := (pivots v).powerset
  let f : ↥S → U := fun s => ⟨∑ i ∈ s.val, v i, U.sum_mem fun i _ => hv i⟩
  have hf : Function.Injective f := by
    intro s t h
    exact Subtype.ext (sums_unique hG (mem_powerset.mp s.property)
      (mem_powerset.mp t.property) (congrArg Subtype.val h))
  have h := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe,show S = (pivots v).powerset from rfl,
    card_powerset] at h

end LogRank.Tile
