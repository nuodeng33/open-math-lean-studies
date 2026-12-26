module

public import RankCompetition.NR01.TransferFree

/-! The combinatorial product of simplices in an orthant slice.
Only incidence data are prescribed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r}
  {S : Finset (Finset (Fin r))} {D E : Finset (Fin r)}

structure SimplexBlocks (p : Pair n r) (S : Finset (Finset (Fin r))) : Prop where
  partition : Partition S
  full : ∀ T, Together p T ↔ ∀ D ∈ S, ¬D ⊆ T

namespace SimplexBlocks

variable (hs : SimplexBlocks p S)
include hs

lemma block (i : Fin r) : ∃ D ∈ S, i ∈ D := by
  have hu : i ∈ S.biUnion id := by rw [hs.partition.1];simp
  exact mem_biUnion.mp hu

lemma disjoint (hd : D ∈ S) (he : E ∈ S) (hne : D ≠ E) : Disjoint D E :=
  hs.partition.2 hd he hne

lemma missing (x : LiftVertices p) (hd : D ∈ S) :
    ∃ i ∈ D, i ∉ act p x :=
  not_subset.mp ((hs.full _).mp ⟨x,Subset.refl _⟩ D hd)

lemma change (x : LiftVertices p) (hd : D ∈ S) {i} (hi : i ∈ D) :
    Together p ((act p x \ D) ∪ D.erase i) := by
  apply (hs.full _).mpr
  intro B hb h
  by_cases he : B = D
  · subst B
    exact (mem_union.mp (h hi)).elim (fun he => (mem_sdiff.mp he).2 hi)
      (fun he => (mem_erase.mp he).1 rfl)
  obtain ⟨j,hj,hj'⟩ := hs.missing x hb
  exact (mem_union.mp (h hj)).elim (fun he => hj' (mem_sdiff.mp he).1)
    (fun hk => disjoint_left.mp (hs.disjoint hb hd he) hj (mem_erase.mp hk).2)

lemma other_active (x : LiftVertices p) (hd : D ∈ S) {i j : Fin r}
    (hi : i ∈ D) (hi' : i ∉ act p x) (hj : j ∈ D) (hne : j ≠ i) : j ∈ act p x := by
  have hu : act p x ⊆ (act p x \ D) ∪ D.erase i := by
    intro k hk
    by_cases hd' : k ∈ D
    · exact mem_union_right _ (mem_erase.mpr ⟨fun he => hi' (he ▸ hk),hd'⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hk,hd'⟩)
  exact act_max (hs.change x hd hi) hu (mem_union_right _ (mem_erase.mpr ⟨hne,hj⟩))

lemma omit_one (x : LiftVertices p) (hd : D ∈ S) :
    ∃ i ∈ D, act p x ∩ D = D.erase i := by
  obtain ⟨i,hi,hi'⟩ := hs.missing x hd
  refine ⟨i,hi,?_⟩
  ext j
  rw [mem_inter,mem_erase]
  exact ⟨fun ⟨hj,hD⟩ => ⟨fun he => hi' (he ▸ hj),hD⟩,
    fun ⟨he,hD⟩ => ⟨hs.other_active x hd hi hi' hD he,hD⟩⟩

lemma mix (x y : LiftVertices p) (hd : D ∈ S) (he : E ∈ S) :
    ∃ z, act p z = (act p x \ (D ∪ E)) ∪ (act p y ∩ (D ∪ E)) := by
  let F := D ∪ E
  let M (x y : LiftVertices p) := (act p x \ F) ∪ (act p y ∩ F)
  have ht (x y : LiftVertices p) : Together p (M x y) := by
    apply (hs.full _).mpr
    intro B hb h
    by_cases hu : B ⊆ F
    · obtain ⟨i,hi,hi'⟩ := hs.missing y hb
      exact (mem_union.mp (h hi)).elim (fun he => (mem_sdiff.mp he).2 (hu hi))
        (fun he => hi' (mem_inter.mp he).1)
    have hd' : Disjoint B D := hs.disjoint hb hd (by rintro rfl;exact hu subset_union_left)
    have he' : Disjoint B E := hs.disjoint hb he (by rintro rfl;exact hu subset_union_right)
    obtain ⟨i,hi,hi'⟩ := hs.missing x hb
    exact (mem_union.mp (h hi)).elim (fun he => hi' (mem_sdiff.mp he).1)
      (fun hk => (mem_union.mp (mem_inter.mp hk).2).elim
        (disjoint_left.mp hd' hi) (disjoint_left.mp he' hi))
  obtain ⟨z,hz⟩ := ht x y
  have hx : act p x ⊆ M z x := by
    intro i hi
    by_cases hh : i ∈ F
    · exact mem_union_right _ (mem_inter.mpr ⟨hi,hh⟩)
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨hz (mem_union_left _ (mem_sdiff.mpr ⟨hi,hh⟩)),hh⟩)
  have hy : act p y ⊆ M y z := by
    intro i hi
    by_cases hh : i ∈ F
    · exact mem_union_right _ (mem_inter.mpr
        ⟨hz (mem_union_right _ (mem_inter.mpr ⟨hi,hh⟩)),hh⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hh⟩)
  refine ⟨z,Subset.antisymm ?_ hz⟩
  intro i hi
  by_cases hh : i ∈ F
  · exact mem_union_right _ (mem_inter.mpr
      ⟨act_max (ht y z) hy (mem_union_right _ (mem_inter.mpr ⟨hi,hh⟩)),hh⟩)
  exact mem_union_left _ (mem_sdiff.mpr
    ⟨act_max (ht z x) hx (mem_union_left _ (mem_sdiff.mpr ⟨hi,hh⟩)),hh⟩)

end SimplexBlocks
end RankCompetition.NR01.Transfer
