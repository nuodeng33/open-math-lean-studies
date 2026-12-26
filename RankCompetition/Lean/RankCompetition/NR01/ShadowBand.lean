module

public import RankCompetition.NR01.ShadowIsolated

/-!
# How the vertices outside a split triangle are confined to one gap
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

variable (C : Wheel W b) {x y : Points W b}

def Member (x : Points W b) : Prop := ∃ r ∈ P.L, P.v r = x

def Filled : Prop := ∃ z : Points W b, P.L ⊆ active z.val

include F M C in
theorem filled_not_touching (hf : P.Filled) : ¬P.touching C := by
  intro ht
  obtain ⟨z,hz⟩ := hf
  exact P.missing (C.picture F M) F (by decide) (C.marked F M P)
    ((P.touching_iff M F C).mpr ht) z hz

theorem common (hi : i ∈ P.L) : P.T ⊆ active (P.v i).val :=
  fun _ h => P.trans_active hi h

theorem off_common (hi : i ∈ P.L) (hk : k ∈ P.T) :
    ¬P.T ⊆ active (F.next (P.v i) k).val :=
  fun h => F.omits (P.trans_active hi hk) (h hk)

include F in
theorem member_iff : P.Member x ↔ P.T ⊆ active x.val := by
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact P.common hr
  intro hx
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) P.three)
  refine F.face_induction P.Member (P.common ha) ⟨a,ha,rfl⟩ ?_ hx
  intro z _ hz k hk hn
  obtain ⟨r,hr,rfl⟩ := hz
  have hkl : k ∈ P.L := by
    by_contra h
    rw [P.act _ hr] at hk
    exact hn (mem_sdiff.mpr ⟨(mem_erase.mp hk).2,h⟩)
  exact ⟨_,hkl,(P.same_simplex F hr hk hkl).symm⟩

include M F in
theorem label_order (hi : i ∈ P.L) (h0 : C.num (P.v i) = 0) :
    ∃ j ∈ P.L, ∃ l ∈ P.L, 0 < C.num (P.v j) ∧ C.num (P.v j) < C.num (P.v l) := by
  have hc : (P.L.erase i).card = 2 := by
    have := card_erase_add_one hi
    have := P.triangles M F C
    omega
  obtain ⟨a,d,hne,he⟩ := card_eq_two.mp hc
  obtain ⟨hai,ha⟩ := mem_erase.mp (show a ∈ P.L.erase i by rw [he]; simp)
  obtain ⟨hdi,hd⟩ := mem_erase.mp (show d ∈ P.L.erase i by rw [he]; simp)
  have := C.num_inj.ne (P.center_ne ha hi hai)
  have := C.num_inj.ne (P.center_ne hd hi hdi)
  rcases lt_or_gt_of_ne (C.num_inj.ne (P.center_ne ha hd hne)) with h|h
  · exact ⟨_,ha,_,hd,by omega,h⟩
  exact ⟨_,hd,_,ha,by omega,h⟩

include M F in
theorem far_apart (hf : P.Filled) (hi : i ∈ P.L) (hj : j ∈ P.L) (hne : i ≠ j)
    (hij : C.num (P.v i) < C.num (P.v j)) :
    C.num (P.v i) + 12 ≤ C.num (P.v j) := by
  let D := C.shift (C.index (P.v i))
  have h0 : D.num (P.v i) = 0 := by simp [D,Wheel.num]
  obtain ⟨a,ha,l,hl,h1,h2⟩ := P.label_order M F D hi h0
  have hia : i ≠ a := by intro e; rw [e] at h0; omega
  have hil : i ≠ l := by intro e; rw [e] at h0; omega
  have hal : a ≠ l := fun e => h2.ne (congrArg (fun t => D.num (P.v t)) e)
  have hmem : j ∈ ({i,a,l} : Finset I) := by
    have he : ({i,a,l} : Finset I) = P.L := eq_of_subset_of_card_le
      (insert_subset hi (insert_subset ha (singleton_subset_iff.mpr hl))) (by
        rw [P.triangles M F C, show ({i,a,l} : Finset I).card = 3 from
          card_eq_three.mpr ⟨i,a,l,hia,hil,hal,rfl⟩])
    rw [he]
    exact hj
  have hq := P.spacings M F D (P.filled_not_touching M F D hf) hi ha hl h0 h1 h2
  have hj' : 12 ≤ D.num (P.v j) := by
    rw [mem_insert,mem_insert,mem_singleton] at hmem
    rcases hmem.resolve_left hne.symm with rfl|rfl <;> omega
  unfold D at hj'
  rw [C.num_shift] at hj'
  have := C.bound (P.v j)
  unfold Wheel.num at *
  omega

include M in
theorem first_gap (hf : P.Filled) (hi : i ∈ P.L) (hk : k ∈ P.T)
    (h0 : C.num (P.v i) = 0) (hpos : C.num (F.next (P.v i) k) = 1) :
    ∃ j ∈ P.L, C.num (P.v j) ≤ 15 ∧
      (∀ r ∈ P.L, r ≠ i → C.num (P.v j) ≤ C.num (P.v r)) ∧
      ∀ z : Points W b, P.T.erase k ⊆ active z.val → ¬P.Member z →
        0 < C.num z ∧ C.num z < C.num (P.v j) := by
  obtain ⟨j,hj,l,hl,h1,h2⟩ := P.label_order M F C hi h0
  have nh := P.filled_not_touching M F C hf
  have h := P.spacings M F C nh hi hj hl h0 h1 h2
  have hij : i ≠ j := fun e => by rw [← e] at h1; omega
  have hil : i ≠ l := fun e => by rw [← e] at h2; omega
  have hjl : j ≠ l := by intro e; rw [e] at h2; omega
  have he : ({i,j,l} : Finset I) = P.L := eq_of_subset_of_card_le
    (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hl))) (by
      rw [P.triangles M F C,show ({i,j,l} : Finset I).card = 3 from
        card_eq_three.mpr ⟨i,j,l,hij,hil,hjl,rfl⟩])
  refine ⟨j,hj,by omega,?_,?_⟩
  · intro r hr ne
    rw [← he,mem_insert,mem_insert,mem_singleton] at hr
    rcases hr.resolve_left ne with rfl|rfl <;> omega
  intro v hv hn
  have hq (r : I) (hr : r ∈ P.L) : v ≠ P.v r := fun e => hn ⟨r,hr,e.symm⟩
  have hlv := P.gap_over M F C nh hi hj hl h0 h1 h2 hk (by omega) hv (hq _ hl)
  have := C.num_inj.ne (hq _ hi)
  have := C.num_inj.ne (hq _ hj)
  omega

include M in
theorem side_surjective (hf : P.Filled) (hk : k ∈ P.T) :
    ∃ i ∈ P.L, C.index (F.next (P.v i) k) = C.index (P.v i) + 1 := by
  have hex (i : I) : ∃ r, i ∈ P.L → r ∈ P.T ∧
      C.index (F.next (P.v i) r) = C.index (P.v i) + 1 := by
    by_cases hi : i ∈ P.L
    · obtain ⟨r,hr,_,_,_,he,_⟩ := P.side_neighbors F C (P.filled_not_touching M F C hf) hi
      exact ⟨r,fun _ => ⟨hr,he⟩⟩
    exact ⟨k,fun h => (hi h).elim⟩
  choose g hg using hex
  have hinj : Set.InjOn g (↑P.L : Set I) := by
    intro a ha r hr ge
    by_contra ne
    let D := C.shift (C.index (P.v a))
    have hD (j : I) (hj : j ∈ P.L) :
        D.index (F.next (P.v j) (g j)) = D.index (P.v j) + 1 := by
      unfold D
      rw [Wheel.index_shift,Wheel.index_shift,(hg _ hj).2]
      abel
    have h0 : D.num (P.v a) = 0 := by simp [D,Wheel.num]
    have hs : D.num (F.next (P.v a) (g a)) = 1 := by
      have e := congrArg Fin.val (hD a ha)
      rw [Fin.val_add] at e
      change D.num (F.next (P.v a) (g a)) = (D.num (P.v a) + 1) % 42 at e
      rw [e,h0]
    obtain ⟨j,_,_,hb,hc⟩ := P.first_gap M F D hf ha (hg _ ha).1 h0 hs
    have hsub : P.T.erase (g a) ⊆ active (F.next (P.v r) (g r)).val := by
      rw [ge]
      intro d hd
      exact F.keeps (P.trans_active hr (hg _ hr).1) (P.trans_active hr (mem_erase.mp hd).2)
        (mem_erase.mp hd).1
    obtain ⟨h1,h2⟩ := hc _ hsub
      (fun hh => P.off_common F hr (hg _ hr).1 ((P.member_iff F).mp hh))
    have := hb r hr (Ne.symm ne)
    have e := congrArg Fin.val (hD r hr)
    rw [Fin.val_add] at e
    change D.num (F.next (P.v r) (g r)) = (D.num (P.v r) + 1) % 42 at e
    have := D.bound (P.v r)
    omega
  have he : P.L.image g = P.T := by
    apply eq_of_subset_of_card_le
    · intro d hd
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
      exact (hg r hr).1
    rw [card_image_of_injOn hinj,T,card_sdiff_of_subset P.subset,P.big,F.full.dim,P.triangles M F C]
  obtain ⟨r,hr,he'⟩ := mem_image.mp (he.symm ▸ hk : k ∈ P.L.image g)
  exact ⟨r,hr,he' ▸ (hg _ hr).2⟩

include M F C in
theorem band (hf : P.Filled) (hk : k ∈ P.T) :
    ∃ D : Wheel W b, ∀ z : Points W b, P.T.erase k ⊆ active z.val → ¬P.Member z →
      0 < D.num z ∧ D.num z ≤ 14 := by
  obtain ⟨a,ha,he⟩ := P.side_surjective M F C hf hk
  let D := C.shift (C.index (P.v a))
  have h0 : D.num (P.v a) = 0 := by simp [D,Wheel.num]
  have h1 : D.num (F.next (P.v a) k) = 1 := by
    unfold D Wheel.num
    rw [Wheel.index_shift,he,add_comm,add_sub_cancel_right]
    rfl
  obtain ⟨_,_,hle,_,hb⟩ := P.first_gap M F D hf ha hk h0 h1
  refine ⟨D,?_⟩
  intro z hz hn
  obtain ⟨hpos,hu⟩ := hb z hz hn
  exact ⟨hpos,by omega⟩

end Packet

end RankCompetition.NR01.Odd.Slice
