module

public import RankCompetition.NR01.ShadowHexApex
public import RankCompetition.NR01.ShadowCycles

/-!
# The ear opposite the two extra tips
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Belt

variable {S : Finset I} (F : FiveSlice W b) (D : Belt W b S 6) {u k : I}

theorem side_active {m : ℕ} [NeZero m] (C : Belt W b S m) (hk : k ∈ S) (s : Fin m) :
    active (C.pt s).val =
      insert k (insert (C.d s) (insert (C.d (s+1)) (S.erase k))) := by
  rw [C.act,insert_comm k,insert_comm k,insert_erase hk]

theorem face_size {m : ℕ} [NeZero m] (C : Belt W b S m) (hk : k ∈ S) (s : Fin m) :
    (insert (C.d s) (S.erase k)).card = 3 := by
  rw [card_insert_of_notMem (fun h => C.off _ (mem_erase.mp h).2),card_erase_add_one hk,C.size]

theorem off_inc {m : ℕ} [NeZero m] (C : Belt W b S m) (hk : k ∈ S) (s : Fin m) :
    k ∉ insert (C.d s) (S.erase k) :=
  fun e => C.off s (((mem_insert.mp e).resolve_right (notMem_erase _ _)) ▸ hk)

theorem off_other {m : ℕ} [NeZero m] (C : Belt W b S m) (k : I)
    {s t : Fin m} (hst : t ≠ s) :
    C.d t ∉ insert (C.d s) (S.erase k) :=
  fun e => C.off t (mem_erase.mp ((mem_insert.mp e).resolve_left (C.injective.ne hst))).2

theorem no_extra {m : ℕ} [NeZero m] (C : Belt W b S m) (k : I)
    (hu : C.spare u) (s : Fin m) : u ∉ insert (C.d s) (S.erase k) :=
  fun e => hu.1 (mem_erase.mp ((mem_insert.mp e).resolve_left (hu.2 _).symm)).2

theorem far_six (h : D.Initial F k u) (hi : F.Isolated) {r : Fin 6}
    (hr : r ∉ D.ears F k) (hs : r ∉ ({0,1} : Finset (Fin 6))) :
    D.tip F k r = D.d (r+3) ∨ D.tip F k r = D.d (r+4) := by
  rcases D.all_labels F h.spare (D.tip F k r) with e|e|⟨s,es⟩
  · exact (D.tip_off F h.member r e).elim
  · apply False.elim
    apply hs
    rw [← D.coordinate F h hi]
    exact mem_filter.mpr ⟨mem_univ _,e⟩
  obtain ⟨h1,h2⟩ := D.tip_fresh F h.member r
  have he : D.tip F k r ≠ D.d (r+1+1) :=
    fun e => hr (mem_union_left _ ((D.mem_starts F).mpr ((D.ear_iff F h.member r).mpr e)))
  have hb : D.tip F k r ≠ D.d (r-1) := by
    intro e
    have hq : D.tip F k (r-1+1) = D.d (r-1) := by rw [sub_add_cancel,e]
    exact hr (mem_union_right _ (mem_image.mpr
      ⟨r-1,(D.back_tip F h.member (r-1)).mp hq,sub_add_cancel _ _⟩))
  rw [es] at h1 h2 he hb ⊢
  have hv : ∀ a b' : Fin 6, a ≠ b' → a ≠ b'+1 → a ≠ b'+1+1 → a ≠ b'-1 →
      a = b'+3 ∨ a = b'+4 := by decide
  exact (hv s r (fun e => h1 (congrArg _ e)) (fun e => h2 (congrArg _ e))
    (fun e => he (congrArg _ e)) (fun e => hb (congrArg _ e))).imp
      (congrArg D.d) (congrArg D.d)

theorem ear_choices (h : D.Initial F k u) (hi : F.Isolated) :
    D.starts F k = {2} ∨ D.starts F k = {3} ∨ D.starts F k = {4} := by
  obtain ⟨r,he⟩ := card_eq_one.mp (D.six_data F hi h.member h.spare).1
  have hd := D.ear_extra F h.member h.spare
  rw [D.coordinate F h hi,ears,he] at hd
  rw [he]
  have ht : ∀ r : Fin 6, Disjoint (({r} : Finset (Fin 6)) ∪
      ({r} : Finset (Fin 6)).image (· + 1)) {0,1} →
      ({r} : Finset (Fin 6)) = {2} ∨ ({r} : Finset (Fin 6)) = {3} ∨
      ({r} : Finset (Fin 6)) = {4} := by decide
  exact ht r hd

theorem one_closed (h : D.Initial F k u)
    {z : Points W b} (hz : insert (D.d 1) (S.erase k) ⊆ active z.val) :
    z = D.pt 0 ∨ z = D.pt 1 ∨ z = D.out F k 1 ∨ z = D.out F k 0 := by
  have hk := h.member
  have hu := h.spare
  have h0 : D.d 0 ≠ k := fun e => D.off _ (e.symm ▸ hk)
  have h2 : k ≠ D.d 2 := fun e => D.off _ (e ▸ hk)
  have h3 : k ≠ u := fun e => hu.1 (e ▸ hk)
  apply F.square_cover (D.face_size hk 1)
    (i := D.d 0) (j := k) (k := D.d 2) (l := u)
    ?_ ?_ ?_ ?_ (D.off_other k (by decide)) (D.off_inc hk _)
    (D.off_other k (by decide)) (D.no_extra k hu _)
    h0 (D.injective.ne (by decide)) (hu.2 _) h2 h3 (hu.2 _) hz
  · rw [D.side_active hk 0,insert_comm k]
    rfl
  · rw [D.side_active hk 1,insert_comm (D.d 1)]
    rfl
  · rw [D.out_act F hk 1,h.one,insert_comm (D.d 1),insert_comm u]
    rfl
  rw [D.out_act F hk 0,h.zero]
  rfl

theorem ear_two_closed (h : D.Initial F k u) (he : D.starts F k = {2})
    {z : Points W b} (hz : insert (D.d 3) (S.erase k) ⊆ active z.val) :
    z = D.pt 2 ∨ z = D.pt 3 ∨ z = D.out F k 2 := by
  have hk := h.member
  have htip : D.tip F k 2 = D.d 4 :=
    (D.ear_iff F hk 2).mp ((D.mem_starts F).mp (by rw [he]; simp))
  apply F.triangle_cover (D.face_size hk 3)
    (i := D.d 2) (j := k) (k := D.d 4)
    ?_ ?_ ?_ (D.off_other k (by decide)) (D.off_inc hk _)
    (D.off_other k (by decide)) (fun e => D.off _ (e.symm ▸ hk))
    (D.injective.ne (by decide)) (fun e => D.off _ (e ▸ hk)) hz
  · rw [D.side_active hk 2,insert_comm k]
    rfl
  · rw [D.side_active hk 3,insert_comm (D.d 3)]
    rfl
  rw [D.out_act F hk 2,htip]
  rfl

theorem four_five (h : D.Initial F k u) (hi : F.Isolated) (he : D.starts F k = {2}) :
    D.tip F k 4 = D.d 2 ∧ D.tip F k 5 = D.d 2 := by
  have hk := h.member
  constructor
  · have h4 : D.tip F k 4 = D.d 1 ∨ D.tip F k 4 = D.d 2 :=
      D.far_six F h hi (r := 4) (by rw [ears,he]; decide) (by decide)
    apply h4.resolve_left
    intro hq
    have ht := D.entered F hk 4
    rw [hq] at ht
    have hu : u ∉ active (D.out F k 4).val := by
      intro hu'
      exact h.spare.2 1 (hq.symm.trans (D.at_tip F hk h.spare _ hu'))
    rcases D.one_closed F h (insert_subset ht (D.out_preserves F hk _)) with e|e|e|e
    · exact D.out_interior F hk _ _ e
    · exact D.out_interior F hk _ _ e
    · rw [e] at hu
      exact hu (D.extra_label F hk (by rw [D.coordinate F h hi]; simp))
    rw [e] at hu
    exact hu (D.extra_label F hk (by rw [D.coordinate F h hi]; simp))
  have h5 : D.tip F k 5 = D.d 2 ∨ D.tip F k 5 = D.d 3 :=
    D.far_six F h hi (r := 5) (by rw [ears,he]; decide) (by decide)
  apply h5.resolve_right
  intro hq
  have ht := D.entered F hk 5
  rw [hq] at ht
  rcases D.ear_two_closed F h he (insert_subset ht (D.out_preserves F hk _)) with e|e|e
  · exact D.out_interior F hk _ _ e
  · exact D.out_interior F hk _ _ e
  have hn := D.out_first F hk 5
  rw [e,D.out_has F hk] at hn
  have htip : D.tip F k 2 = D.d 4 :=
    (D.ear_iff F hk 2).mp ((D.mem_starts F).mp (by rw [he]; simp))
  rw [htip,D.injective.eq_iff] at hn
  exact (by decide : ¬((5:Fin 6) = 4 ∨ 5 = (2:Fin 6) ∨ (5:Fin 6) = 2+1)) hn

theorem no_ear_two (h : D.Initial F k u) (hi : F.Isolated) :
    D.starts F k ≠ {2} := by
  intro he
  obtain ⟨h4,h5⟩ := D.four_five F h hi he
  have hk := h.member
  let X := insert (D.d 2) (S.erase k)
  have hs : X.card = 3 := D.face_size hk _
  have hv1 : X ⊆ active (D.pt 1).val := insert_subset (D.second 1)
    ((erase_subset _ _).trans (D.mem _))
  have hv2 : X ⊆ active (D.pt 2).val := insert_subset (D.first _)
    ((erase_subset _ _).trans (D.mem _))
  have hw1 : X ⊆ active (D.out F k 1).val :=
    insert_subset (D.out_second F hk 1) (D.out_preserves F hk _)
  have hw4 : X ⊆ active (D.out F k 4).val :=
    insert_subset (h4 ▸ D.entered F hk 4) (D.out_preserves F hk _)
  have hw5 : X ⊆ active (D.out F k 5).val :=
    insert_subset (h5 ▸ D.entered F hk 5) (D.out_preserves F hk _)
  have hused : FiveSlice.used W b X = Xᶜ := by
    refine Subset.antisymm (filter_subset _ _) ?_
    intro r hr
    have hn := mem_compl.mp hr
    refine FiveSlice.mem_used.mpr ⟨hn,?_⟩
    rcases D.all_labels F h.spare r with hr|rfl|⟨s,rfl⟩
    · exact ⟨_,D.mem _ hr,hv1⟩
    · exact ⟨_,h.one ▸ D.entered F hk 1,hw1⟩
    fin_cases s
    · exact ⟨_,D.out_second F hk 5,hw5⟩
    · exact ⟨_,D.first 1,hv1⟩
    · exact (hn (mem_insert_self _ _)).elim
    · exact ⟨_,D.second 2,hv2⟩
    · exact ⟨_,D.out_first F hk 4,hw4⟩
    exact ⟨_,D.out_first F hk 5,hw5⟩
  have hle := F.polygon_bound hi hs
  rw [F.three_count hs,hused,card_compl,F.labels,hs] at hle
  omega

def flip : Belt W b S 6 where
  d := fun t => D.d (2-t)
  pt := fun t => D.pt (1-t)
  lo := D.lo
  hi := D.hi
  size := D.size
  injective := fun _ _ e => sub_right_inj.mp (D.injective e)
  off := fun _ => D.off _
  act := by
    intro t
    have h : (1:Fin 6)-t+1 = 2-t := by
      rw [show (2:Fin 6) = 1+1 from rfl]
      abel
    have h' : (2:Fin 6)-(t+1) = 1-t := by
      rw [show (2:Fin 6) = 1+1 from rfl]
      abel
    rw [D.act,h,h',insert_comm]

theorem flip_initial (h : D.Initial F k u) : D.flip.Initial F k u :=
  ⟨h.member,⟨h.spare.1,fun _ => h.spare.2 _⟩,h.one,h.zero⟩

theorem ear_three (h : D.Initial F k u) (hi : F.Isolated) :
    D.starts F k = {3} := by
  rcases D.ear_choices F h hi with e|e|e
  · exact (D.no_ear_two F h hi e).elim
  · exact e
  have hmem : 4 ∈ D.starts F k := by rw [e]; simp
  have hflip : 2 ∈ D.flip.starts F k :=
    (D.flip.mem_starts F).mpr ((D.mem_starts F).mp hmem).symm
  apply (D.flip.no_ear_two F (D.flip_initial F h) hi).elim
  symm
  exact eq_of_subset_of_card_le (singleton_subset_iff.mpr hflip)
    (by rw [(D.flip.six_data F hi h.member (D.flip_initial F h).spare).1,card_singleton])

end Belt
end RankCompetition.NR01.Odd.Slice
