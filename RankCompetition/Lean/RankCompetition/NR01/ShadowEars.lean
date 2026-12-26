module

public import RankCompetition.NR01.ShadowTips

/-!
# Counting the transverse tips of a putative hexagon
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace FiveSlice

variable (F : FiveSlice W b) {x y : Points W b} {i j : I}

theorem four_entries (h : F.Isolated) (x : Points W b) :
    4 ≤ ((active x.val).image (F.add x)).card := by
  by_cases hi : F.Distinct x
  · rw [card_image_of_injOn hi,F.full.card]
    decide
  unfold Distinct Set.InjOn at hi
  push Not at hi
  obtain ⟨k,hk,l,hl,he,ne⟩ := hi
  have hinj : Set.InjOn (F.add x) (↑((active x.val).erase k) : Set I) := by
    intro a ha b' hb e
    obtain ⟨hak,hax⟩ := mem_erase.mp ha
    obtain ⟨hbk,hbx⟩ := mem_erase.mp hb
    by_contra hn
    have h1 := (h x _ hk _ hl ne he _ hax _ hbx hn e).resolve_left hak
    have h2 := (h x _ hk _ hl ne he _ hbx _ hax (Ne.symm hn) e.symm).resolve_left hbk
    exact hn (h1.trans h2.symm)
  have hcard := card_le_card (image_subset_image (f := F.add x) (erase_subset k (active x.val)))
  rw [card_image_of_injOn hinj] at hcard
  have hq := card_erase_add_one hk
  rw [F.full.card] at hq
  omega

end FiveSlice

namespace Belt

variable {S : Finset I} {m : ℕ} [NeZero m]
  (C : Belt W b S m) (F : FiveSlice W b) {k u : I} {r : Fin m}

def spare (u : I) : Prop := u ∉ S ∧ ∀ s, C.d s ≠ u

def ears (k : I) := C.starts F k ∪ (C.starts F k).image (· + 1)

def extra (k u : I) := univ.filter fun t => C.tip F k t = u

def distant (k u : I) := (C.ears F k ∪ C.extra F k u)ᶜ

theorem ear_count (hi : F.Isolated) (hk : k ∈ S) :
    (C.ears F k).card = 2 * (C.starts F k).card := by
  have hdis : Disjoint (C.starts F k) ((C.starts F k).image (· + 1)) := by
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    exact C.interlace F hi hk hk hs ht
  unfold ears
  rw [card_union_of_disjoint hdis,
    card_image_of_injective _ (fun _ _ e => add_right_cancel e),two_mul]

theorem ear_forward (hk : k ∈ S) (hr : r ∈ C.starts F k) :
    C.tip F k r = F.add (C.pt r) (C.d r) :=
  ((C.ear_iff F hk r).mp ((C.mem_starts F).mp hr)).trans (C.side_label F r).symm

theorem tip_before (r : Fin m) :
    F.add (C.pt r) (C.d (r+1)) = C.d (r-1) := by
  have he := F.back_add (C.first (r-1))
  rw [C.side_label F,C.advance F,sub_add_cancel] at he
  exact he

theorem ear_label (hk : k ∈ S) (hr : r ∈ C.ears F k) :
    C.tip F k r = F.add (C.pt r) (C.d r) ∨
      C.tip F k r = F.add (C.pt r) (C.d (r+1)) := by
  rcases mem_union.mp hr with hd|hd
  · exact Or.inl (C.ear_forward F hk hd)
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
  exact Or.inr (C.ear_back F hk _ ((C.mem_starts F).mp hs))

theorem ear_extra (hk : k ∈ S) (hu : C.spare u) :
    Disjoint (C.ears F k) (C.extra F k u) := by
  apply disjoint_left.mpr
  intro t ht hh
  have he := (mem_filter.mp hh).2
  rcases C.ear_label F hk ht with h|h
  · rw [h,C.side_label F] at he
    exact hu.2 _ he
  rw [h,C.tip_before F] at he
  exact hu.2 _ he

theorem distant_count (hi : F.Isolated) (hk : k ∈ S) (hu : C.spare u) :
    (C.distant F k u).card + 2 * (C.starts F k).card + (C.extra F k u).card = m := by
  unfold distant
  rw [← C.ear_count F hi hk,add_assoc,← card_union_of_disjoint (C.ear_extra F hk hu),
    card_compl_add_card,Fintype.card_fin]

theorem has_distant (hi : F.Isolated) (u : I) (r : Fin m) :
    ∃ k ∈ S, r ∈ C.distant F k u := by
  by_contra! hn
  let a := F.add (C.pt r) (C.d r)
  let d := F.add (C.pt r) (C.d (r+1))
  have hs : (active (C.pt r).val).image (F.add (C.pt r)) ⊆ {a,d,u} := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    rw [C.act] at hk
    simp only [mem_insert,mem_singleton]
    rcases mem_insert.mp hk with rfl|hk'
    · exact Or.inl rfl
    rcases mem_insert.mp hk' with rfl|hkS
    · exact Or.inr (Or.inl rfl)
    have hq : r ∈ C.ears F k ∪ C.extra F k u := by
      by_contra e
      exact hn k hkS (mem_compl.mpr e)
    rcases mem_union.mp hq with he|he
    · exact (C.ear_label F hkS he).imp_right Or.inl
    exact Or.inr (Or.inr (mem_filter.mp he).2)
  have hle := ((F.four_entries hi _).trans (card_le_card hs)).trans (card_insert_le _ _)
  have hh := card_insert_le d ({u} : Finset I)
  rw [card_singleton] at hh
  omega

theorem distant_total (hi : F.Isolated) (u : I) :
    m ≤ ∑ k ∈ S, (C.distant F k u).card := by
  have he : S.biUnion (fun k => C.distant F k u) = univ := by
    ext r
    rw [mem_biUnion]
    exact iff_of_true (C.has_distant F hi u r) (mem_univ _)
  have h : (S.biUnion fun k => C.distant F k u).card ≤
      ∑ k ∈ S, (C.distant F k u).card := card_biUnion_le
  rw [he,card_univ,Fintype.card_fin] at h
  exact h

include F in
theorem absent (hu : C.spare u) {x : Points W b} (hx : S ⊆ active x.val) :
    u ∉ active x.val := by
  obtain ⟨t,rfl⟩ := C.covers F hx
  rw [C.act]
  intro e
  exact hu.1 ((mem_insert.mp ((mem_insert.mp e).resolve_left
    (hu.2 t).symm)).resolve_left (hu.2 _).symm)

def reached (k : I) : Finset (Points W b) :=
  FiveSlice.onFace W b S ∪ univ.image (C.out F k)

def rest (k : I) : Finset (Points W b) :=
  FiveSlice.onFace W b (S.erase k) \ C.reached F k

theorem reach_size (hi : F.Isolated) (hk : k ∈ S) :
    (C.reached F k).card + (C.starts F k).card = 2*m := by
  have he : univ.image (C.out F k) = (C.starts F k)ᶜ.image (C.out F k) := by
    refine Subset.antisymm ?_ (image_subset_image (subset_univ _))
    intro x hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    by_cases hr : r ∈ C.starts F k
    · exact mem_image.mpr ⟨r+1,mem_compl.mpr (C.interlace F hi hk hk hr),
        ((C.mem_starts F).mp hr).symm⟩
    exact mem_image.mpr ⟨r,mem_compl.mpr hr,rfl⟩
  have inj : Set.InjOn (C.out F k) (↑(C.starts F k)ᶜ : Set (Fin m)) := by
    intro a ha b' hb e
    exact C.out_injective F hk (fun h => mem_compl.mp ha ((C.mem_starts F).mpr h))
      (fun h => mem_compl.mp hb ((C.mem_starts F).mpr h)) e
  have hdis : Disjoint (FiveSlice.onFace W b S) (univ.image (C.out F k)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨s,_,rfl⟩ := mem_image.mp hy
    exact F.omits (C.mem _ hk) ((FiveSlice.mem_onFace.mp hx) hk)
  rw [reached,card_union_of_disjoint hdis,C.count F,he,card_image_of_injOn inj,add_assoc,
    card_compl_add_card,Fintype.card_fin,two_mul]

theorem rest_size (hk : k ∈ S) :
    (C.rest F k).card + (C.reached F k).card = (FiveSlice.onFace W b (S.erase k)).card := by
  have hsub : C.reached F k ⊆ FiveSlice.onFace W b (S.erase k) := by
    intro z hz
    apply FiveSlice.mem_onFace.mpr
    rcases mem_union.mp hz with h|h
    · exact (erase_subset _ _).trans (FiveSlice.mem_onFace.mp h)
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    exact C.out_preserves F hk _
  exact card_sdiff_add_card_eq_card hsub

theorem at_tip (hk : k ∈ S) (hu : C.spare u) (s : Fin m)
    (h : u ∈ active (C.out F k s).val) : C.tip F k s = u :=
  F.add_of_new (C.mem s hk) (C.absent F hu (C.mem s)) h

theorem extra_label (hk : k ∈ S) {s : Fin m} (hs : s ∈ C.extra F k u) :
    u ∈ active (C.out F k s).val := by
  have he := (mem_filter.mp hs).2
  rw [C.out_act F hk,he]
  exact mem_insert_self _ _

theorem extra_cover (hk : k ∈ S) (hu : C.spare u) :
    FiveSlice.onFace W b (insert u (S.erase k)) ⊆
      C.rest F k ∪ (C.extra F k u).image (C.out F k) := by
  intro x hx
  obtain ⟨hxu,hxS⟩ := insert_subset_iff.mp (FiveSlice.mem_onFace.mp hx)
  by_cases h : x ∈ C.reached F k
  · rcases mem_union.mp h with h'|h'
    · exact (C.absent F hu (FiveSlice.mem_onFace.mp h') hxu).elim
    obtain ⟨r,_,rfl⟩ := mem_image.mp h'
    exact mem_union_right _ (mem_image.mpr
      ⟨r,mem_filter.mpr ⟨mem_univ _,C.at_tip F hk hu r hxu⟩,rfl⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨FiveSlice.mem_onFace.mpr hxS,h⟩)

theorem extra_count (hk : k ∈ S) (hu : C.spare u)
    (h : 11 ≤ (FiveSlice.onFace W b (S.erase k)).card) :
    3 ≤ (C.rest F k).card + (C.extra F k u).card := by
  have hs : (S.erase k).card = 2 := by
    have := card_erase_add_one hk
    have := C.size
    omega
  have used : FiveSlice.used W b (S.erase k) = (S.erase k)ᶜ := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    change (S.erase k)ᶜ.card ≤ (FiveSlice.used W b (S.erase k)).card
    have := F.two_count hs
    rw [card_compl,F.labels,hs]
    omega
  have hu' : u ∉ S.erase k := fun h => hu.1 (mem_erase.mp h).2
  have he : u ∈ FiveSlice.used W b (S.erase k) := by rw [used]; exact mem_compl.mpr hu'
  obtain ⟨_,x,hx,hxs⟩ := FiveSlice.mem_used.mp he
  have hn := (F.three_bound (by rw [card_insert_of_notMem hu',hs])
    (insert_subset hx hxs)).1
  exact ((hn.trans (card_le_card (C.extra_cover F hk hu))).trans
    (card_union_le _ _)).trans (Nat.add_le_add le_rfl card_image_le)

theorem extra_succ (hk : k ∈ S) (hu : C.spare u)
    (h0 : C.rest F k = ∅) (hr : r ∈ C.extra F k u) : r+1 ∈ C.extra F k u := by
  let w := C.out F k r
  let x := F.next w (C.d r)
  have h1 : C.d r ∈ active w.val := C.out_first F hk _
  have hu' : u ∈ active x.val :=
    F.keeps h1 (C.extra_label F hk hr) (hu.2 _).symm
  have hh : C.d (r+1) ∈ active x.val :=
    F.keeps h1 (C.out_second F hk r) (C.sep _).1.symm
  have hsub : S.erase k ⊆ active x.val := by
    intro a ha
    exact F.keeps h1 (C.out_preserves F hk _ ha)
      (fun e => C.off r (e ▸ (mem_erase.mp ha).2))
  have h := C.extra_cover F hk hu
    (FiveSlice.mem_onFace.mpr (insert_subset hu' hsub))
  rw [h0,empty_union] at h
  obtain ⟨t,ht,he⟩ := mem_image.mp h
  have htr : t ≠ r := by
    intro e
    subst t
    exact (F.linked h1).ne he
  rw [← he,C.out_act F hk,(mem_filter.mp ht).2] at hh
  have h' := (mem_insert.mp hh).resolve_left (hu.2 _)
  rcases mem_insert.mp h' with e|e
  · exact (C.injective e).symm ▸ ht
  rcases mem_insert.mp e with he'|he'
  · exact (htr (add_right_cancel (C.injective he').symm)).elim
  exact (C.off _ (mem_erase.mp he').2).elim

open Fin.NatCast in
theorem all_extra (hk : k ∈ S) (hu : C.spare u)
    (h0 : C.rest F k = ∅) (hr : (C.extra F k u).Nonempty) : C.extra F k u = univ := by
  obtain ⟨r,hr⟩ := hr
  have ha (a : ℕ) : r + (a : Fin m) ∈ C.extra F k u := by
    induction a with
    | zero => simpa using hr
    | succ a ih =>
      have hs : ((a+1 : ℕ) : Fin m) = (a : Fin m) + 1 := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_one',Fin.val_natCast,Fin.val_natCast]
        exact Nat.add_mod a 1 m
      rw [hs,← add_assoc]
      exact C.extra_succ F hk hu h0 ih
  apply eq_univ_of_forall
  intro s
  have he : (((s-r).val : ℕ) : Fin m) = s-r := by
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (s-r).isLt]
  have he' : r + (s-r) = s := by abel
  simpa only [he,he'] using ha (s-r).val

section Six

variable (D : Belt W b S 6)

theorem six_large (hi : F.Isolated) (hk : k ∈ S) (hs : (D.starts F k).card ≤ 1) :
    (FiveSlice.onFace W b (S.erase k)).card = 12 ∧
      (D.rest F k).card = (D.starts F k).card := by
  have hc : (S.erase k).card = 2 := by
    have := card_erase_add_one hk
    have := D.size
    omega
  have := D.reach_size F hi hk
  have := D.rest_size F hk
  have := F.two_count hc
  have := F.pair_few hc
  omega

theorem six_distant_le (hi : F.Isolated) (hk : k ∈ S) (hu : D.spare u) :
    (D.distant F k u).card ≤ 2 * (D.starts F k).card := by
  have hc := D.distant_count F hi hk hu
  by_cases hs : (D.starts F k).card ≤ 1
  · obtain ⟨hf,hr⟩ := D.six_large F hi hk hs
    have he := D.extra_count F hk hu (by omega)
    by_cases h : (D.starts F k).card = 0
    · have hx := D.all_extra F hk hu (card_eq_zero.mp (by omega))
        (card_pos.mp (by omega))
      rw [hx,card_univ,Fintype.card_fin] at hc
      omega
    omega
  omega

theorem six_total (hi : F.Isolated) (hu : D.spare u) :
    (∑ k ∈ S, (D.starts F k).card) = 3 ∧
      ∀ k ∈ S, (D.distant F k u).card = 2 * (D.starts F k).card := by
  have hle := D.starts_bound F hi
  have hge := D.distant_total F hi u
  have hs := sum_le_sum (fun k hk => D.six_distant_le F hi hk hu)
  rw [← mul_sum] at hs
  refine ⟨by omega,?_⟩
  intro k hk
  by_contra hn
  have ht := sum_lt_sum (fun l hl => D.six_distant_le F hi hl hu)
    ⟨k,hk,lt_of_le_of_ne (D.six_distant_le F hi hk hu) hn⟩
  rw [← mul_sum] at ht
  omega

theorem six_data (hi : F.Isolated) (hk : k ∈ S) (hu : D.spare u) :
    (D.starts F k).card = 1 ∧ (D.extra F k u).card = 2 ∧
      (D.distant F k u).card = 2 ∧ (D.rest F k).card = 1 := by
  obtain ⟨ht,ha⟩ := D.six_total F hi hu
  have hb (j : I) (hj : j ∈ S) : (D.starts F j).card ≤ 1 := by
    have := ha _ hj
    have := D.distant_count F hi hj hu
    omega
  have hs := hb _ hk
  have hr := (D.six_large F hi hk hs).2
  have hc := D.distant_count F hi hk hu
  have he := ha _ hk
  have hl : 1 ≤ (D.starts F k).card := by
    by_contra! h
    have hx := sum_lt_sum hb ⟨k,hk,h⟩
    rw [sum_const,D.size,smul_eq_mul] at hx
    omega
  omega

end Six

end Belt

end RankCompetition.NR01.Odd.Slice
