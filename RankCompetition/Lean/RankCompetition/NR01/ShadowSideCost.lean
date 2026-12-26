module

public import RankCompetition.NR01.ShadowComplement

/-!
# Counting pentagonal sides adjacent to a triangle
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : FiveSlice W b)
  {i j k l : I}


variable (C : Wheel W b) {r a d : I}

def crossing (k : I) : Finset I := P.L.filter fun d =>
  ∃ i ∈ P.L, ∃ j ∈ P.L, i ≠ d ∧ j ≠ d ∧ F.add (P.v i) k ≠ F.add (P.v j) k

theorem three_list (hL : P.L = {i,j,d}) {f : I → I}
    (e : f i = f j) (e' : f i = f d) : ∀ r ∈ P.L, ∀ s ∈ P.L, f r = f s := by
  have he (r : I) (hr : r ∈ P.L) : f i = f r := by
    rw [hL,mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · rfl
    · exact e
    exact e'
  exact fun r hr s hs => (he r hr).symm.trans (he s hs)

include M F C in
theorem third_label (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : i ≠ j) :
    ∃ d ∈ P.L, i ≠ d ∧ j ≠ d ∧ P.L = {i,j,d} := by
  have hcard : (P.L \ {i,j}).card = 1 := by
    rw [card_sdiff_of_subset (insert_subset hi (singleton_subset_iff.mpr hj)),
      P.triangles M F C,card_insert_of_notMem (by simp [hne]),card_singleton]
  obtain ⟨d,hd⟩ := card_eq_one.mp hcard
  obtain ⟨hd',hne'⟩ := mem_sdiff.mp (show d ∈ P.L \ {i,j} by rw [hd]; simp)
  have hid : i ≠ d := fun e => hne' (by rw [e]; simp)
  have hjd : j ≠ d := fun e => hne' (by rw [e]; simp)
  refine ⟨d,hd',hid,hjd,?_⟩
  symm
  apply eq_of_subset_of_card_le
    (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hd')))
  rw [P.triangles M F C,show ({i,j,d} : Finset I).card = 3 from
    card_eq_three.mpr ⟨_,_,_,hne,hid,hjd,rfl⟩]

include M C in
theorem beside_prism (hk : k ∈ P.T) (hl : l ∈ P.T) (hkl : k ≠ l) (hp : P.Prism F l)
    (hi : i ∈ P.L) (hd : d ∈ P.L) (hid : i ≠ d) :
    F.add (P.v i) k ≠ F.add (P.v d) k := by
  intro he
  obtain ⟨j,hj,hij,hdj,hL⟩ := P.third_label M F C hi hd hid
  have hne : F.add (P.v i) k ≠ F.add (P.v j) k := by
    intro he'
    exact hkl (P.one_prism M F C hk hl
      (P.three_list hL (f := fun s => F.add (P.v s) k) he he') hp)
  have hcard : (P.T \ {k,l}).card = 1 := by
    rw [card_sdiff_of_subset (insert_subset hk (singleton_subset_iff.mpr hl)),
      P.transverse_size M F C,card_insert_of_notMem (by simp [hkl]),card_singleton]
  obtain ⟨r,hr⟩ := card_eq_one.mp hcard
  obtain ⟨hr',hne'⟩ := mem_sdiff.mp (show r ∈ P.T \ {k,l} by rw [hr]; simp)
  have hkr : k ≠ r := fun e => hne' (by rw [e]; simp)
  have hlr : l ≠ r := fun e => hne' (by rw [e]; simp)
  have hs : Short W b := fun {_} => F.polygon_five M C
  have h1 := P.force_other F hs (F.isolated M C) hi hj hd hij hid hdj.symm
    hk hl hr' hkl hkr hlr he hne hp
  have h2 := P.force_other F hs (F.isolated M C) hd hj hi hdj hid.symm hij.symm
    hk hl hr' hkl hkr hlr he.symm (fun e => hne (he.trans e)) hp
  exact hlr (P.one_prism M F C hl hr' hp
    (P.three_list hL (f := fun s => F.add (P.v s) r) (h1.trans h2.symm) h1))

include M C in
theorem full_cost (hk : k ∈ P.T) (hl : l ∈ P.T) (hkl : k ≠ l) (hp : P.Prism F l) :
    (P.crossing F k).card = 3 := by
  have he : P.crossing F k = P.L := by
    refine Subset.antisymm (filter_subset _ _) ?_
    intro d hd
    have hcard : (P.L.erase d).card = 2 := by
      have := card_erase_add_one hd
      have := P.triangles M F C
      omega
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hcard
    obtain ⟨hid,hi⟩ := mem_erase.mp (show i ∈ P.L.erase d by rw [he]; simp)
    obtain ⟨hjd,hj⟩ := mem_erase.mp (show j ∈ P.L.erase d by rw [he]; simp)
    exact mem_filter.mpr ⟨hd,i,hi,j,hj,hid,hjd,P.beside_prism M F C hk hl hkl hp hi hj hij⟩
  rw [he,P.triangles M F C]

include M C in
theorem nonzero_cost (hp : ¬ P.Prism F k) : 2 ≤ (P.crossing F k).card := by
  unfold Prism at hp
  push Not at hp
  obtain ⟨i,hi,j,hj,hne⟩ := hp
  have hij : i ≠ j := fun e => hne (by rw [e])
  obtain ⟨d,hd,hid,hjd,_⟩ := P.third_label M F C hi hj hij
  have h : d ∈ P.crossing F k := mem_filter.mpr ⟨hd,i,hi,j,hj,hid,hjd,hne⟩
  by_cases he : F.add (P.v i) k = F.add (P.v d) k
  · have h' : i ∈ P.crossing F k :=
      mem_filter.mpr ⟨hi,d,hd,j,hj,hid.symm,hij.symm,fun e => hne (he.trans e)⟩
    exact one_lt_card.mpr ⟨i,h',d,h,hid⟩
  have h' : j ∈ P.crossing F k := mem_filter.mpr ⟨hj,i,hi,d,hd,hij,hjd.symm,he⟩
  exact one_lt_card.mpr ⟨j,h',d,h,hjd⟩

include M C in
theorem side_cost : 6 ≤ ∑ k ∈ P.T, (P.crossing F k).card := by
  by_cases ht : ∃ l ∈ P.T, P.Prism F l
  · obtain ⟨l,hl,hp⟩ := ht
    have h2 : (P.T.erase l).card = 2 := by
      have := card_erase_add_one hl
      have := P.transverse_size M F C
      omega
    have he : ∑ k ∈ P.T.erase l, (P.crossing F k).card = ∑ _k ∈ P.T.erase l, 3 := by
      apply sum_congr rfl
      intro a ha
      exact P.full_cost M F C (mem_erase.mp ha).2 hl (mem_erase.mp ha).1 hp
    rw [← add_sum_erase _ _ hl,he,sum_const,h2,smul_eq_mul]
    omega
  have hn (k : I) (hk : k ∈ P.T) := P.nonzero_cost M F C (k := k) (fun he => ht ⟨k,hk,he⟩)
  have h := sum_le_sum hn
  rw [sum_const,P.transverse_size M F C,smul_eq_mul] at h
  exact h


end Packet

end RankCompetition.NR01.Odd.Slice
