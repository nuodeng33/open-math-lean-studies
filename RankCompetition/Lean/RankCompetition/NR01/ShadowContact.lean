module

public import RankCompetition.NR01.ShadowPrism

/-!
# A split triangle would force a long gap inside the opposite triangle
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

variable (C : Wheel W b)

include M in
theorem split_contacts (hnt : ¬ P.touching C) (hk : k ∈ P.T) :
    ∃ i ∈ P.L, C.index (F.next (P.v i) k) = C.index (P.v i) + 1 := by
  have hex (i : I) : ∃ r, i ∈ P.L → r ∈ P.T ∧
      C.index (F.next (P.v i) r) = C.index (P.v i) + 1 := by
    by_cases hi : i ∈ P.L
    · obtain ⟨r,hr,_,_,_,he,_⟩ := P.side_neighbors F C hnt hi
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
    have hd : ¬ P.touching D := fun h => hnt ((P.touching_shift C _).mp h)
    obtain ⟨j,hj,l,hl,hj',hl'⟩ := P.label_order M F D ha h0
    have hsp := P.spacings M F D hd ha hj hl h0 hj' hl'
    have hmem : ({a,j,l} : Finset I) = P.L := by
      apply eq_of_subset_of_card_le (insert_subset ha (insert_subset hj (singleton_subset_iff.mpr hl)))
      rw [P.triangles M F C]
      exact (card_eq_three.mpr ⟨a,j,l,by intro e; rw [e] at h0; omega,
        by intro e; rw [e] at h0; omega,by intro e; rw [e] at hl'; omega,rfl⟩).ge
    have hq := P.narrow_gap M F D hd ha hj hl h0 hj' hl' (hg _ ha).1 (by omega) hr
    rw [ge] at hq
    have e := congrArg Fin.val (hD r hr)
    rw [Fin.val_add] at e
    change D.num (F.next (P.v r) (g r)) = (D.num (P.v r) + 1) % 42 at e
    have hr' : r ∈ P.L := hr
    rw [← hmem,mem_insert,mem_insert,mem_singleton] at hr'
    rcases hr'.resolve_left (Ne.symm ne) with rfl|rfl <;> omega
  have he : P.L.image g = P.T := by
    apply eq_of_subset_of_card_le
    · intro d hd
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
      exact (hg r hr).1
    rw [card_image_of_injOn hinj,P.transverse_size M F C,P.triangles M F C]
  obtain ⟨r,hr,he'⟩ := mem_image.mp (he.symm ▸ hk : k ∈ P.L.image g)
  exact ⟨r,hr,he' ▸ (hg _ hr).2⟩

include M F in
theorem initial_spacing (hi : i ∈ P.L) (hj : j ∈ P.L)
    (h0 : C.num (P.v i) = 0) (h1 : 2 < C.num (P.v j))
    (h2 : ∀ r ∈ P.L, C.num (P.v r) < 15) : False := by
  have he : 41 ∉ P.positions C := by
    intro e
    obtain ⟨r,hr,hr'⟩ := (P.mem_positions C).mp e
    have := h2 r hr
    omega
  by_cases ht : P.touching C
  · have hp := P.tight_prefix M F C ht ((P.mem_positions C).mpr ⟨_,hi,h0⟩) he
    have hm : C.num (P.v j) ∈ P.positions C := (P.mem_positions C).mpr ⟨_,hj,rfl⟩
    rw [hp,P.triangles M F C,mem_range] at hm
    omega
  obtain ⟨a,ha,d,hd,ha',hd'⟩ := P.label_order M F C hi h0
  have hs := P.spacings M F C ht hi ha hd h0 ha' hd'
  have := h2 d hd
  omega

include M in
theorem prism_touching (hk : k ∈ P.T) (hp : P.Prism F k) : P.touching C := by
  by_contra hnt
  obtain ⟨Q,t,_,hL,_,hQ,_⟩ := P.opposite M F C hk hp
  obtain ⟨a,ha,he⟩ := P.split_contacts M F C hnt hk
  let D := C.shift (C.index (P.v a))
  have h0 : D.num (P.v a) = 0 := by simp [D,Wheel.num]
  have h1 : D.num (F.next (P.v a) k) = 1 := by
    unfold D Wheel.num
    rw [Wheel.index_shift,he,add_comm,add_sub_cancel_right]
    rfl
  have hd : ¬P.touching D := fun h => hnt ((P.touching_shift C _).mp h)
  obtain ⟨j,hj,l,hl,hj',hl'⟩ := P.label_order M F D ha h0
  have hsp := P.spacings M F D hd ha hj hl h0 hj' hl'
  obtain ⟨_,r,hr,er,ej,_,_⟩ := P.gap_contact M F D hd ha hj hl h0 hj' hl'
  have hkr : k = r := F.next_inj _ (P.trans_active ha hk) (P.trans_active ha hr)
    (D.num_inj (h1.trans er.symm))
  subst r
  let E := D.shift 1
  apply Q.initial_spacing M F E (i := a) (j := j) (by rw [hL]; exact ha)
    (by rw [hL]; exact hj)
  · rw [hQ _ ha]
    unfold E
    rw [D.num_shift]
    unfold Wheel.num at *
    omega
  · rw [hQ _ hj]
    unfold E
    rw [D.num_shift]
    unfold Wheel.num at *
    omega
  intro s hs
  rw [hL] at hs
  have ht := P.narrow_gap M F D hd ha hj hl h0 hj' hl' hk (by omega) hs
  rw [hQ _ hs]
  unfold E
  rw [D.num_shift]
  unfold Wheel.num at *
  omega

include M C in
theorem prism_stable (hk : k ∈ P.T) (hp : P.Prism F k) : P.Stable F k := by
  obtain ⟨Q,t,ht,hL,hp',hQ,hQ'⟩ := P.opposite M F C hk hp
  have touch := P.prism_touching M F C hk hp
  have touch' := Q.prism_touching M F C ht hp'
  intro i hi
  have hi' : i ∈ Q.L := by rw [hL]; exact hi
  have hx := P.expansion (C.picture F M) F (by decide) (C.marked F M P)
    ((P.touching_iff M F C).mpr touch) hi hk
  have hy := Q.expansion (C.picture F M) F (by decide) (C.marked F M Q)
    ((Q.touching_iff M F C).mpr touch') hi' ht
  rw [factor,le_div_iff₀ (Q.v_pos hi'),one_mul,hQ' i hi,hQ i hi] at hy
  exact le_antisymm ((div_le_iff₀ (P.v_pos hi)).mpr (by rw [one_mul]; exact hy)) hx


end Packet

end RankCompetition.NR01.Odd.Slice
