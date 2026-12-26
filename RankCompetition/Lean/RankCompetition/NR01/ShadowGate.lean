module

public import RankCompetition.NR01.ShadowJoint

/-!
# The two rows attached to a transverse label
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)}

def block (U : Finset (Fin r)) := univ.filter fun i => F.A i ⊆ U

omit [NeZero n] in
theorem mem_block : i ∈ F.block U ↔ F.A i ⊆ U := by simp [block]

omit [NeZero n] in
theorem card_block (hu : U.card = d+1) : (F.block U).card ≤ d+1 := by
  have hh (x : Fin n) (h : x ∈ F.block U) : ∃ s ∈ U, U.erase s = F.A x := by
    have hs := F.mem_block.mp h
    obtain ⟨s,he⟩ := card_eq_one.mp
      (show (U \ F.A x).card = 1 by rw [card_sdiff_of_subset hs,hu,F.cols.1];omega)
    obtain ⟨h1,h2⟩ := mem_sdiff.mp (show s ∈ U \ F.A x by rw [he]; simp)
    refine ⟨s,h1,?_⟩
    symm
    refine eq_of_subset_of_card_le (fun _ hr => mem_erase.mpr ⟨fun e => h2 (e ▸ hr),hs hr⟩) ?_
    have := card_erase_add_one h1
    rw [F.cols.1]
    omega
  have hs : (F.block U).image F.A ⊆ U.image U.erase := by
    intro T h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_image.mpr (hh i hi)
  have hle := (card_le_card hs).trans card_image_le
  rw [card_image_of_injective _ F.A_inj,hu] at hle
  exact hle

omit [NeZero n] in
theorem missing (hu : U.card = d+1) (hi : i ∈ F.block U) :
    ∃ s ∈ U, s ∉ F.A i ∧ F.A i = U.erase s := by
  have hs := F.mem_block.mp hi
  obtain ⟨s,he⟩ := card_eq_one.mp
    (show (U \ F.A i).card = 1 by rw [card_sdiff_of_subset hs,hu,F.cols.1];omega)
  obtain ⟨h1,h2⟩ := mem_sdiff.mp (show s ∈ U \ F.A i by rw [he]; simp)
  refine ⟨s,h1,h2,?_⟩
  refine eq_of_subset_of_card_le (fun _ hr => mem_erase.mpr ⟨fun e => h2 (e ▸ hr),hs hr⟩) ?_
  have := card_erase_add_one h1
  rw [F.cols.1]
  omega

def boundary (U : Finset (Fin r)) (a : Fin n) :=
  (a ∈ F.block U ∧ a+1 ∉ F.block U) ∨ (a+1 ∈ F.block U ∧ a ∉ F.block U)

structure Gate (U : Finset (Fin r)) (t : Fin r) (a b : Fin n) : Prop where
  size : U.card = d+1
  diff : a ≠ b
  member : t ∈ U
  rows : F.B a ∪ F.B b = U.erase t
  fixed : ∀ i ∈ F.block U, t ∈ F.A i

omit [NeZero n] in
theorem Gate.left {G : Joint n r d} (h : G.Gate U t a b) : G.B a ⊆ U.erase t :=
  h.rows ▸ subset_union_left

omit [NeZero n] in
theorem Gate.right {G : Joint n r d} (h : G.Gate U t a b) : G.B b ⊆ U.erase t :=
  h.rows ▸ subset_union_right

omit [NeZero n] in
theorem Gate.swap {G : Joint n r d} (h : G.Gate U t a b) : G.Gate U t b a :=
  ⟨h.size,h.diff.symm,h.member,(union_comm _ _).trans h.rows,h.fixed⟩

theorem gate (hu : U.card = d+1) (ha : F.boundary U a) :
    ∃ t b, F.Gate U t a b := by
  obtain ⟨x,hx,hxa,hy⟩ : ∃ x ∈ F.block U, incidentAt a x ∧
      ∀ y ∈ F.block U, incidentAt a y → y = x := by
    rcases ha with ⟨h,h'⟩|⟨h,h'⟩
    · exact ⟨a,h,Or.inl rfl,fun y hy he => he.resolve_right (fun e => h' (e ▸ hy))⟩
    exact ⟨a+1,h,Or.inr rfl,fun y hy he => he.resolve_left (fun e => h' (e ▸ hy))⟩
  obtain ⟨s,hs,hns,_⟩ := F.missing hu hx
  have hsub := F.contact.mpr hxa
  obtain ⟨t,ht,ht'⟩ := exists_mem_notMem_of_card_lt_card
    (show (F.B a).card < (F.A x).card by rw [F.cols.1];have := F.B_size a;omega)
  have htu := F.mem_block.mp hx ht
  have hf (i : Fin n) (hi : i ∈ F.block U) : t ∈ F.A i := by
    by_contra hn
    have hei : F.A i = U.erase t := by
      refine eq_of_subset_of_card_le (fun _ h =>
        mem_erase.mpr ⟨fun e => hn (e ▸ h),F.mem_block.mp hi h⟩) ?_
      have := card_erase_add_one htu
      rw [F.cols.1]
      omega
    have hia : incidentAt a i := F.contact.mp (by
      rw [hei]
      exact fun _ h => mem_erase.mpr ⟨fun e => ht' (e ▸ h),F.mem_block.mp hx (hsub h)⟩)
    exact hn ((hy i hi hia).symm ▸ ht)
  obtain ⟨b,hb,hb'⟩ := F.counterpart (show s ∉ F.B a from fun h => hns (hsub h))
  have hsa : F.B a ⊆ U.erase t :=
    fun _ h => mem_erase.mpr ⟨fun e => ht' (e ▸ h),F.mem_block.mp hx (hsub h)⟩
  have hsb : F.B b ⊆ U.erase t :=
    hb'.trans (insert_subset (mem_erase.mpr ⟨fun e => hns (e.symm ▸ ht),hs⟩) hsa)
  refine ⟨t,b,hu,hb.symm,htu,?_,hf⟩
  apply eq_of_subset_of_card_le (union_subset hsa hsb)
  have hl : F.B a ⊂ F.B a ∪ F.B b := by
    refine ⟨subset_union_left,?_⟩
    intro h
    exact hb (F.B_inj (eq_of_subset_of_card_le (subset_union_right.trans h)
      (by have := F.B_size b; have := F.B_size a; omega)))
  have := card_lt_card hl
  have := card_erase_add_one htu
  have := F.B_size a
  omega

theorem gate_disjoint (h : F.Gate U t a b) (ha : incidentAt a i) (hb : incidentAt b i) :
    False := by
  have he : U.erase t = F.A i := by
    apply eq_of_subset_of_card_le
    · rw [← h.rows]
      exact union_subset (F.contact.mpr ha) (F.contact.mpr hb)
    rw [F.cols.1]
    have := card_erase_add_one h.member
    have := h.size
    omega
  have ht := h.fixed i (F.mem_block.mpr (by rw [← he]; exact erase_subset _ _))
  rw [← he] at ht
  exact notMem_erase _ _ ht

end Joint

end RankCompetition.NR01.Odd.Cubic
