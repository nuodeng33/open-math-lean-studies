module

public import RankCompetition.NR01.TransferThirtyBlock

/-! Each position in a block has a single label outside the
base. Only this private label contributes at an opposite
position avoiding the base. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

variable {F : System} {i j t : Site} {l : Label}

lemma System.disjoint (F : System) (h : i+j = 0 ∨ i+j = 1) :
    Disjoint (F.X.mask i) (F.Y.mask j) := by
  have he := F.matrix i j
  rw [(zeros _).mpr h] at he
  have hh := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => mul_nonneg (F.X.nn _ _) (F.Y.nn _ _))).mp he
  exact disjoint_left.mpr fun k hx hy =>
    mul_ne_zero (F.X.on.mp hx) (F.Y.on.mp hy) (hh k (mem_univ _))

namespace Block

variable (P : Block F)

abbrev C := common F.X P.base
abbrev D := away F.Y P.base

lemma zero : 0 ∈ P.C := P.origin

lemma sparse (hi : i ∈ P.C) (h : i+j = 0 ∨ i+j = 1) : j ∈ P.D :=
  mem_away.mpr ((F.disjoint h).mono_left (mem_common.mp hi))

lemma pair : 0 ∈ P.D ∧ 1 ∈ P.D :=
  ⟨P.sparse P.zero (Or.inl (zero_add _)),P.sparse P.zero (Or.inr (zero_add _))⟩

lemma private_exists (hi : i ∈ P.C) : ∃ l, l ∉ P.base ∧ F.X.mask i = insert l P.base := by
  have hs := mem_common.mp hi
  have hc : (F.X.mask i \ P.base).card = 1 := by rw [card_sdiff_of_subset hs,F.X.size,P.size]
  obtain ⟨l,hl⟩ := card_eq_one.mp hc
  have ht := mem_sdiff.mp (show l ∈ F.X.mask i \ P.base from hl.symm ▸ mem_singleton_self _)
  exact ⟨l,ht.2,(eq_of_subset_of_card_le (insert_subset ht.1 hs)
    (by rw [F.X.size,card_insert_of_notMem ht.2,P.size])).symm⟩

def tag (i : Site) := if hi : i ∈ P.C then (P.private_exists hi).choose else 0

lemma tagged (hi : i ∈ P.C) : P.tag i ∉ P.base ∧ F.X.mask i = insert (P.tag i) P.base := by
  simp only [tag,hi,↓reduceDIte]
  exact (P.private_exists hi).choose_spec

lemma tag_mem (hi : i ∈ P.C) : P.tag i ∈ F.X.mask i := by
  rw [(P.tagged hi).2];exact mem_insert_self _ _

lemma tag_inj (hi : i ∈ P.C) (ht : t ∈ P.C) (h : P.tag i = P.tag t) : i = t := by
  apply F.X.inj
  change F.X.mask i = F.X.mask t
  rw [(P.tagged hi).2,(P.tagged ht).2,h]

lemma on_base (hj : j ∈ P.D) (hl : l ∈ P.base) : F.Y.val j l = 0 :=
  F.Y.off.mp (disjoint_left.mp (mem_away.mp hj) hl)

lemma single (hi : i ∈ P.C) (hj : j ∈ P.D) :
    value (i+j) = F.X.val i (P.tag i)*F.Y.val j (P.tag i) := by
  rw [← F.matrix]
  refine sum_eq_single_of_mem _ (mem_univ _) fun k _ hne => ?_
  by_cases hk : k ∈ F.X.mask i
  · rw [(P.tagged hi).2] at hk
    rw [P.on_base hj ((mem_insert.mp hk).resolve_left hne),mul_zero]
  rw [F.X.off.mp hk,zero_mul]

lemma inactive (hi : i ∈ P.C) (hj : j ∈ P.D) :
    P.tag i ∉ F.Y.mask j ↔ i+j = 0 ∨ i+j = 1 := by
  rw [F.Y.off,← zeros,P.single hi hj,mul_eq_zero]
  exact (or_iff_right (F.X.on.mp (P.tag_mem hi))).symm

end Block

end RankCompetition.NR01.Odd.Thirty
