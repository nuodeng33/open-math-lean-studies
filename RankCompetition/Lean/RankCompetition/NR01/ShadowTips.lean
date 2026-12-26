module

public import RankCompetition.NR01.ShadowBelt

/-!
# Transverse pivots from a polygonal face
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

/-- At most one pair of directions at any vertex can enter a common
label. Equivalently, the maximal simplices of positive dimension at
least two are disjoint triangles. -/
def FiveSlice.Isolated (F : FiveSlice W b) : Prop :=
  ∀ x : Points W b, ∀ i ∈ active x.val, ∀ j ∈ active x.val,
    i ≠ j → F.add x i = F.add x j →
    ∀ k ∈ active x.val, ∀ l ∈ active x.val, k ≠ l → F.add x k = F.add x l → k = i ∨ k = j

namespace Belt

variable {S : Finset I} {m : ℕ} [NeZero m] (C : Belt W b S m) (F : FiveSlice W b)
  {k l : I} {r s : Fin m}

theorem pt_injective : Function.Injective C.pt := by
  intro a b he
  have h (i j : Fin m) (e : C.pt i = C.pt j) : i = j ∨ i = j+1 := by
    have h' := C.first i
    rw [e,C.act j] at h'
    exact (mem_insert.mp h').imp (fun e => C.injective e) fun hh =>
      C.injective ((mem_insert.mp hh).resolve_right (C.off i))
  rcases h a b he with h' | h'
  · exact h'
  rcases h b a he.symm with h'' | h''
  · exact h''.symm
  exact ((C.sep a).2 (congrArg C.d (h'.trans (congrArg (· + 1) h'')))).elim

abbrev out (k : I) (r : Fin m) := F.next (C.pt r) k
abbrev tip (k : I) (r : Fin m) := F.add (C.pt r) k

theorem side_label (r : Fin m) : F.add (C.pt r) (C.d r) = C.d (r+1+1) := by
  apply F.add_of_new (C.first _)
  · exact C.not_adjacent r _ (fun e => (C.sep r).2 (congrArg C.d e.symm))
      (fun e => (C.sep (r+1)).1 (congrArg C.d e.symm))
  rw [C.advance F]
  exact C.second (r+1)

theorem out_act (hk : k ∈ S) (r : Fin m) :
    active (C.out F k r).val =
      insert (C.tip F k r) (insert (C.d r) (insert (C.d (r+1)) (S.erase k))) := by
  unfold out tip
  rw [F.exchange (C.mem r hk),C.act]
  have h1 : C.d r ≠ k := fun e => C.off r (e.symm ▸ hk)
  have h2 : C.d (r+1) ≠ k := fun e => C.off _ (e.symm ▸ hk)
  ext l
  simp only [mem_insert,mem_erase]
  by_cases e : l = k
  · subst l
    simp [h1.symm,h2.symm]
  tauto

theorem tip_off (hk : k ∈ S) (r : Fin m) : C.tip F k r ∉ S :=
  fun h => F.enters (C.mem r hk) (C.mem r h)

theorem out_preserves (hk : k ∈ S) (r : Fin m) :
    S.erase k ⊆ active (C.out F k r).val :=
  fun _ h => F.keeps (C.mem r hk) (C.mem r (mem_erase.mp h).2) (mem_erase.mp h).1

theorem out_first (hk : k ∈ S) (r : Fin m) :
    C.d r ∈ active (C.out F k r).val :=
  F.keeps (C.mem r hk) (C.first r) (fun e => C.off r (e.symm ▸ hk))

theorem out_second (hk : k ∈ S) (r : Fin m) :
    C.d (r+1) ∈ active (C.out F k r).val :=
  F.keeps (C.mem r hk) (C.second r) (fun e => C.off _ (e.symm ▸ hk))

theorem ear_iff (hk : k ∈ S) (r : Fin m) :
    C.out F k r = C.out F k (r+1) ↔ C.tip F k r = C.d (r+1+1) := by
  constructor
  · intro e
    apply F.add_of_new (C.mem r hk)
    · rw [← C.side_label F r]
      exact F.enters (C.first r)
    rw [show F.next (C.pt r) k = _ from e]
    exact C.out_second F hk _
  intro he
  symm
  apply F.unique (C.mem (r+1) hk) (F.omits (C.mem r hk))
  intro i hi hn
  rw [C.act] at hi
  rcases mem_insert.mp hi with rfl|h
  · exact C.out_second F hk _
  rcases mem_insert.mp h with rfl|h'
  · rw [← he]
    exact (F.star (C.pt r)).adds _ (C.mem r hk)
  exact C.out_preserves F hk _ (mem_erase.mpr ⟨hn,h'⟩)

theorem ear_back (hk : k ∈ S) (r : Fin m)
    (he : C.out F k r = C.out F k (r+1)) :
    C.tip F k (r+1) = F.add (C.pt (r+1)) (C.d (r+1+1)) := by
  have ha := C.advance F r
  have hh := F.back_add (C.first r)
  rw [C.side_label F,ha] at hh
  rw [hh]
  apply F.add_of_new (C.mem _ hk)
  · exact C.not_adjacent _ _ (fun e => (C.sep r).1 (congrArg C.d e))
      (fun e => (C.sep r).2 (congrArg C.d e))
  rw [show F.next (C.pt (r+1)) k = _ from he.symm]
  exact C.out_first F hk _

theorem out_injective (hk : k ∈ S)
    (hr : C.out F k r ≠ C.out F k (r+1)) (hs : C.out F k s ≠ C.out F k (s+1))
    (he : C.out F k r = C.out F k s) : r = s := by
  by_contra hn
  have hrs : r ≠ s + 1 := fun e => hs (e ▸ he.symm)
  have hsr : s ≠ r + 1 := fun e => hr (e ▸ he)
  have hx := C.not_adjacent s r hn hrs
  have hy := C.not_adjacent s (r+1) (Ne.symm hsr)
    (fun e => hn (add_right_cancel e))
  have h1 := C.out_first F hk r
  have h2 := C.out_second F hk r
  rw [he] at h1 h2
  exact (C.sep r).1 ((F.add_of_new (C.mem s hk) hx h1).symm.trans
    (F.add_of_new (C.mem s hk) hy h2))

def starts (k : I) : Finset (Fin m) := univ.filter fun r => C.out F k r = C.out F k (r+1)

@[simp] theorem mem_starts : r ∈ C.starts F k ↔ C.out F k r = C.out F k (r+1) := by
  simp [starts]

theorem separated (hi : F.Isolated) (hk : k ∈ S) (hl : l ∈ S)
    (hr : r ∈ C.starts F k) (hs : r ∈ C.starts F l) : l = k := by
  have h1 : F.add (C.pt r) k = F.add (C.pt r) (C.d r) :=
    ((C.ear_iff F hk r).mp (C.mem_starts F |>.mp hr)).trans (C.side_label F r).symm
  have h2 : F.add (C.pt r) l = F.add (C.pt r) (C.d r) :=
    ((C.ear_iff F hl r).mp (C.mem_starts F |>.mp hs)).trans (C.side_label F r).symm
  have hne (j : I) (hj : j ∈ S) : j ≠ C.d r := fun e => C.off r (e ▸ hj)
  exact (hi _ _ (C.mem _ hk) _ (C.first r) (hne k hk) h1
    _ (C.mem _ hl) _ (C.first r) (hne l hl) h2).resolve_right (hne _ hl)

theorem interlace (hi : F.Isolated) (hk : k ∈ S) (hl : l ∈ S)
    (hr : r ∈ C.starts F k) (hs : r+1 ∈ C.starts F l) : False := by
  have h1 := C.ear_back F hk _ ((C.mem_starts F).mp hr)
  have h2 : F.add (C.pt (r+1)) l = F.add (C.pt (r+1)) (C.d (r+1)) :=
    ((C.ear_iff F hl _).mp ((C.mem_starts F).mp hs)).trans (C.side_label F _).symm
  have hne : C.d (r+1) ≠ k := fun e => C.off _ (e.symm ▸ hk)
  have ha : k ≠ C.d (r+1+1) := fun e => C.off _ (e ▸ hk)
  have hb : C.d (r+1) ≠ l := fun e => C.off _ (e.symm ▸ hl)
  exact (hi _ _ (C.mem _ hk) _ (C.second (r+1)) ha h1 _
    (C.first (r+1)) _ (C.mem _ hl) hb h2.symm).elim hne (C.sep _).1

theorem starts_bound (hi : F.Isolated) :
    2 * (∑ k ∈ S, (C.starts F k).card) ≤ m := by
  have hdis : (↑S : Set I).PairwiseDisjoint (C.starts F) := by
    intro k hk l hl ne
    exact disjoint_left.mpr fun _ h h' => ne (C.separated F hi hk hl h h').symm
  let T := S.biUnion (C.starts F)
  have hd : Disjoint (T.image (· + 1)) T := by
    apply disjoint_left.mpr
    intro r hr hs
    obtain ⟨s,hst,rfl⟩ := mem_image.mp hr
    obtain ⟨k,hk,hsk⟩ := mem_biUnion.mp hst
    obtain ⟨l,hl,hsl⟩ := mem_biUnion.mp hs
    exact C.interlace F hi hk hl hsk hsl
  have h := card_le_univ (T.image (· + 1) ∪ T)
  rw [card_union_of_disjoint hd,card_image_of_injective _ (fun _ _ e => add_right_cancel e),
    Fintype.card_fin,← two_mul] at h
  rw [← card_biUnion hdis]
  exact h

theorem length_bound (hk : k ∈ S) :
    2*m ≤ (FiveSlice.onFace W b (S.erase k)).card + (C.starts F k).card := by
  let X := FiveSlice.onFace W b S
  let Y := (C.starts F k)ᶜ.image (C.out F k)
  have inj : Set.InjOn (C.out F k) (↑(C.starts F k)ᶜ : Set (Fin m)) := by
    intro u hu v hv e
    exact C.out_injective F hk (fun h => mem_compl.mp hu ((C.mem_starts F).mpr h))
      (fun h => mem_compl.mp hv ((C.mem_starts F).mpr h)) e
  have hdis : Disjoint X Y := by
    refine disjoint_left.mpr ?_
    intro u hu hv
    obtain ⟨r,_,rfl⟩ := mem_image.mp hv
    exact F.omits (C.mem _ hk) ((FiveSlice.mem_onFace.mp hu) hk)
  have hsub : X ∪ Y ⊆ FiveSlice.onFace W b (S.erase k) := by
    intro z hz
    apply FiveSlice.mem_onFace.mpr
    rcases mem_union.mp hz with h|h
    · exact (erase_subset _ _).trans (FiveSlice.mem_onFace.mp h)
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    exact C.out_preserves F hk _
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdis,show X.card = m from C.count F,
    show Y.card = m - (C.starts F k).card by
      unfold Y
      rw [card_image_of_injOn inj,card_compl,Fintype.card_fin]] at h
  omega

include C in
theorem six_or_less (hi : F.Isolated) : m ≤ 6 := by
  have h (k : I) (hk : k ∈ S) : 2*m ≤ 12 + (C.starts F k).card := by
    have hs : (S.erase k).card = 2 := by
      have := card_erase_add_one hk
      have := C.size
      omega
    exact (C.length_bound F hk).trans (Nat.add_le_add (F.pair_few hs) le_rfl)
  have he := sum_le_sum h
  rw [sum_const,sum_add_distrib,sum_const,C.size,smul_eq_mul,smul_eq_mul] at he
  have := C.starts_bound F hi
  omega

end Belt
end RankCompetition.NR01.Odd.Slice
