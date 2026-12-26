module

public import RankCompetition.NR01.TransferSimplex

/-! Encode a position by the class of its nonzero label in each
block. Several labels can represent the same class. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r} {S : Finset (Finset (Fin r))}
  {D E : Finset (Fin r)} {α : Type*}

namespace SimplexBlocks

variable (hs : SimplexBlocks p S)

def owner (i : Fin r) := (hs.block i).choose

lemma owner_mem (i : Fin r) : hs.owner i ∈ S := (hs.block i).choose_spec.1

lemma mem_owner (i : Fin r) : i ∈ hs.owner i := (hs.block i).choose_spec.2

lemma owner_eq (hd : D ∈ S) {i : Fin r} (hi : i ∈ D) : hs.owner i = D := by
  by_contra he
  exact disjoint_left.mp (hs.disjoint (hs.owner_mem i) hd he) (hs.mem_owner i) hi

variable (symbol : Fin r → α)

def stamp (i : Fin r) : Finset (Fin r) × α := (hs.owner i,symbol i)

def canonical (i : Fin r) : Fin r :=
  let _ : Nonempty (Fin r) := ⟨i⟩
  Function.invFun (hs.stamp symbol) (hs.stamp symbol i)

lemma stamp_canonical (i : Fin r) :
    hs.stamp symbol (hs.canonical symbol i) = hs.stamp symbol i := by
  let _ : Nonempty (Fin r) := ⟨i⟩
  exact Function.invFun_eq (f := hs.stamp symbol) ⟨i,rfl⟩

lemma canonical_eq {i j : Fin r} :
    hs.canonical symbol i = hs.canonical symbol j ↔ hs.stamp symbol i = hs.stamp symbol j := by
  constructor
  · intro h
    rw [← hs.stamp_canonical symbol i,h,hs.stamp_canonical]
  let _ : Nonempty (Fin r) := ⟨i⟩
  exact congrArg (Function.invFun (hs.stamp symbol))

lemma canonical_idem (i : Fin r) :
    hs.canonical symbol (hs.canonical symbol i) = hs.canonical symbol i :=
  (hs.canonical_eq symbol).mpr (hs.stamp_canonical symbol i)

lemma canonical_mem (hd : D ∈ S) {i : Fin r} :
    hs.canonical symbol i ∈ D ↔ i ∈ D := by
  have he := (Prod.mk.inj (hs.stamp_canonical symbol i)).1
  constructor
  · intro h
    rw [← hs.owner_eq hd h,he]
    exact hs.mem_owner i
  intro h
  rw [← hs.owner_eq hd h,← he]
  exact hs.mem_owner _

def message (y : LiftVertices p) := ((act p y)ᶜ).image (hs.canonical symbol)

lemma same_message {y z : LiftVertices p} (he : hs.message symbol y = hs.message symbol z)
    {i} (hi : i ∉ act p y) :
    ∃ j, j ∉ act p z ∧ hs.owner i = hs.owner j ∧ symbol i = symbol j := by
  have hm : hs.canonical symbol i ∈ hs.message symbol z := by
    rw [← he]
    exact mem_image_of_mem _ (mem_compl.mpr hi)
  obtain ⟨j,hj,h⟩ := mem_image.mp hm
  exact ⟨j,mem_compl.mp hj,Prod.mk.inj ((hs.canonical_eq symbol).mp h.symm)⟩

lemma message_inter (y : LiftVertices p) (hd : D ∈ S) :
    ∃ i ∈ D, hs.message symbol y ∩ D = {i} := by
  obtain ⟨i,hi,hi'⟩ := hs.missing y hd
  have hh := (hs.canonical_mem symbol hd).mpr hi
  refine ⟨hs.canonical symbol i,hh,Subset.antisymm ?_
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_image_of_mem _ (mem_compl.mpr hi'),hh⟩))⟩
  intro k hk
  obtain ⟨hk,hk'⟩ := mem_inter.mp hk
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
  have hji : j = i := by
    by_contra e
    exact mem_compl.mp hj (hs.other_active y hd hi hi'
      ((hs.canonical_mem symbol hd).mp hk') e)
  exact mem_singleton.mpr (congrArg _ hji)

lemma message_fixed {y : LiftVertices p} {i} (hi : i ∈ hs.message symbol y) :
    hs.canonical symbol i = i := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  exact hs.canonical_idem symbol k

lemma message_actual (hd : D ∈ S) (h : ∀ i ∈ D, hs.canonical symbol i = i)
    {y : LiftVertices p} {i} (hi : i ∈ D) (hm : i ∈ hs.message symbol y) :
    i ∉ act p y := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  rw [h j ((hs.canonical_mem symbol hd).mp hi)]
  exact mem_compl.mp hj

lemma symbol_injective (hd : D ∈ S) (h : ∀ i ∈ D, hs.canonical symbol i = i) :
    Set.InjOn symbol D := by
  intro i hi j hj he
  have he' : hs.stamp symbol i = hs.stamp symbol j := by
    rw [stamp,stamp,hs.owner_eq hd hi,hs.owner_eq hd hj,he]
  exact (h i hi).symm.trans (((hs.canonical_eq symbol).mpr he').trans (h j hj))

end SimplexBlocks
end RankCompetition.NR01.Transfer
