module

public import RankCompetition.NR01.ShadowRatios

/-!
# Local depth and simplex witnesses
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

theorem next_inj (x : Points W b) :
    Set.InjOn (F.next x) (↑(active x.val) : Set I) := by
  intro k hk l hl e
  by_contra ne
  have he := F.keeps hl hk ne
  rw [← e] at he
  exact F.omits hk he

def onFace (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (S : Finset I) :
    Finset (Points W b) := univ.filter fun z => S ⊆ active z.val

@[simp] theorem mem_onFace {S : Finset I} :
    x ∈ onFace W b S ↔ S ⊆ active x.val := by simp [onFace]

include F in
theorem pair_many {S : Finset I} (hS : S.card = 2) :
    4 ≤ (onFace W b S).card := by
  obtain ⟨v,hv⟩ := F.full.cover S hS.le
  let J := active v.val \ S
  have hs : insert v (J.image (F.next v)) ⊆ onFace W b S := by
    apply insert_subset (mem_onFace.mpr hv)
    intro w hw
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
    obtain ⟨hkv,hks⟩ := mem_sdiff.mp hk
    exact mem_onFace.mpr fun _ h => F.keeps hkv (hv h) fun e => hks (e ▸ h)
  have hnot : v ∉ J.image (F.next v) := by
    intro h
    obtain ⟨k,hk,he⟩ := mem_image.mp h
    exact (F.linked (mem_sdiff.mp hk).1).ne he.symm
  have hi : Set.InjOn (F.next v) (↑J : Set I) :=
    (F.next_inj v).mono (show ↑J ⊆ (↑(active v.val) : Set I) from
      fun _ hk => (mem_sdiff.mp hk).1)
  have h := card_le_card hs
  rw [card_insert_of_notMem hnot, card_image_of_injOn hi,
    show J.card = 3 by rw [card_sdiff_of_subset hv,F.full.card,hS]] at h
  exact h

omit F in
theorem loses_one {B : Finset I} (h : Linked x y) :
    (active x.val ∩ B).card ≤ (active y.val ∩ B).card + 1 := by
  obtain ⟨k,_,_,he⟩ := h
  have hsub : active x.val ∩ B ⊆ insert k (active y.val ∩ B) := by
    intro l hl
    obtain ⟨hlx,hB⟩ := mem_inter.mp hl
    by_cases e : l = k
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert_of_mem (mem_inter.mpr ⟨he _ hlx e,hB⟩)
  exact (card_le_card hsub).trans (card_insert_le _ _)

include F in
theorem deep (z : Points W b) :
    ∃ v : Points W b, 3 ≤ (active v.val ∩ (active z.val)ᶜ).card := by
  let B := (active z.val)ᶜ
  let pairs := B.powersetCard 2
  let near := insert z (neighbors z)
  let far := pairs.biUnion (onFace W b)
  by_contra! h
  have exactPair {S : Finset I} (hs : S ∈ pairs)
      {v : Points W b} (hv : v ∈ onFace W b S) : S = active v.val ∩ B := by
    obtain ⟨hS,hc⟩ := mem_powersetCard.mp hs
    refine eq_of_subset_of_card_le (subset_inter (mem_onFace.mp hv) hS) ?_
    rw [hc]
    exact Nat.le_of_lt_succ (h v)
  have hp : (↑pairs : Set (Finset I)).PairwiseDisjoint (onFace W b) := by
    intro S hs T ht ne
    exact disjoint_left.mpr fun _ hv hw => ne ((exactPair hs hv).trans (exactPair ht hw).symm)
  have hfar : 40 ≤ far.card := by
    have he := sum_le_sum (s := pairs) (f := fun _ => 4)
      (g := fun S => (onFace W b S).card)
      (fun _ hS => F.pair_many (mem_powersetCard.mp hS).2)
    rw [sum_const, smul_eq_mul, ← card_biUnion hp] at he
    have hcount : pairs.card = 10 := by
      unfold pairs B
      rw [card_powersetCard,card_compl,F.full.card,F.labels]
      decide
    rw [hcount] at he
    exact he
  have hne : z ∉ neighbors z := fun hz => (mem_neighbors.mp hz).ne rfl
  have hnear : near.card = 6 := by
    unfold near
    rw [card_insert_of_notMem hne, neighbors_card F.full.simple F.ray, F.full.dim]
  have hdis : Disjoint near far := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨S,hS,hV⟩ := mem_biUnion.mp hw
    have he := (exactPair hS hV).symm
    have hc : (active v.val ∩ B).card = 2 := by rw [he,(mem_powersetCard.mp hS).2]
    have h0 : (active z.val ∩ B).card = 0 := by simp [B]
    rcases mem_insert.mp hv with rfl | hv'
    · omega
    have hr := (mem_neighbors.mp hv').reverse ((F.full.card _).trans (F.full.card _).symm)
    have hl := loses_one (B := B) hr
    omega
  have hle := card_le_univ (near ∪ far)
  rw [card_union_of_disjoint hdis,F.full.size] at hle
  omega

include F in
/-- Any six labels supporting at least three vertices give a maximal simplex. -/
theorem six {U : Finset I} (hU : U.card = 6)
    {V : Finset (Points W b)} (hV : 3 ≤ V.card) (h : ∀ z ∈ V, active z.val ⊆ U) :
    ∃ P : Packet W b, P.U = U ∧ V.card ≤ P.L.card := by
  let L := U.filter fun k => ∃ v : Points W b, active v.val = U.erase k
  have hsub : L ⊆ U := filter_subset _ _
  have hc : V.card ≤ L.card := by
    have hle : V.image (fun z => active z.val) ⊆ L.image U.erase := by
      intro T ht
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      obtain ⟨k,hk,hn⟩ := exists_mem_notMem_of_card_lt_card
        (s := active z.val) (t := U) (by rw [hU,F.full.card]; decide)
      have he : active z.val = U.erase k := by
        apply eq_of_subset_of_card_le
        · exact fun a ha => mem_erase.mpr ⟨fun e => hn (e ▸ ha), h z hz ha⟩
        have := card_erase_add_one hk
        rw [F.full.card]
        omega
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,z,he⟩,he.symm⟩
    have hcard := (card_le_card hle).trans card_image_le
    rw [card_image_of_injective _ (active_injective W b)] at hcard
    exact hcard
  obtain ⟨z,_⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hV)
  have hpoints (k : I) : ∃ v : Points W b, k ∈ L → active v.val = U.erase k := by
    by_cases hk : k ∈ L
    · obtain ⟨w,hw⟩ := (mem_filter.mp hk).2
      exact ⟨w,fun _ => hw⟩
    exact ⟨z,fun he => (hk he).elim⟩
  choose v hv using hpoints
  refine ⟨⟨U,L,by rw [hU,F.full.dim],hsub,hV.trans hc,v,hv,?_⟩,rfl,hc⟩
  intro k hk w hw
  obtain ⟨hku,hkl⟩ := mem_sdiff.mp hk
  apply hkl
  refine mem_filter.mpr ⟨hku,w,(eq_of_subset_of_card_le hw ?_).symm⟩
  have := card_erase_add_one hku
  rw [F.full.card]
  omega

include F in
theorem packet_of_repeat (hx : ¬F.Distinct x) :
    ∃ (P : Packet W b) (a : I), a ∉ active x.val ∧ P.U = insert a (active x.val) := by
  unfold Distinct Set.InjOn at hx
  push Not at hx
  obtain ⟨i,hi,j,hj,he,hne⟩ := hx
  have ha := F.enters hi
  let U := insert (F.add x i) (active x.val)
  let V : Finset (Points W b) := {x,F.next x i,F.next x j}
  have hv : V.card = 3 := card_eq_three.mpr
    ⟨_,_,_,(F.linked hi).ne,(F.linked hj).ne,fun e => hne (F.next_inj x hi hj e),rfl⟩
  have hU : U.card = 6 := by unfold U; rw [card_insert_of_notMem ha,F.full.card]
  have h (v : Points W b) (hV : v ∈ V) : active v.val ⊆ U := by
    simp only [V,mem_insert,mem_singleton] at hV
    unfold U
    rcases hV with rfl|rfl|rfl
    · exact subset_insert _ _
    · rw [F.exchange hi]
      exact insert_subset_insert _ (erase_subset _ _)
    · rw [F.exchange hj,he]
      exact insert_subset_insert _ (erase_subset _ _)
  obtain ⟨P,hp,_⟩ := F.six hU (by omega : 3 ≤ V.card) h
  exact ⟨P,_,ha,hp⟩

include F in
theorem pair_leaves {n : ℕ} (M : Picture n W b) (z : Points W b)
    (hi : i ∉ active z.val) (hj : j ∈ active z.val) :
    ∃ x : Points W b, i ∈ active x.val ∧ j ∈ active x.val ∧ ¬active x.val ⊆ insert i (active z.val) := by
  by_contra! h
  let S : Finset I := {i,j}
  have hc : S.card = 2 := by
    have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
    simp [S,ne]
  let V := insert z (onFace W b S)
  have hv : 5 ≤ V.card := by
    have hn : z ∉ onFace W b S := fun hz => hi (mem_onFace.mp hz (mem_insert_self _ _))
    unfold V
    rw [card_insert_of_notMem hn]
    exact Nat.succ_le_succ (F.pair_many hc)
  have hs (v : Points W b) (hh : v ∈ V) : active v.val ⊆ insert i (active z.val) := by
    rcases mem_insert.mp hh with rfl|e
    · exact subset_insert _ _
    have he := mem_onFace.mp e
    exact h v (he (mem_insert_self _ _)) (he (mem_insert_of_mem (mem_singleton_self _)))
  obtain ⟨P,_,hp⟩ := F.six (by rw [card_insert_of_notMem hi,F.full.card] :
    (insert i (active z.val)).card = 6) (by omega : 3 ≤ V.card) hs
  have ht := P.transverse_two M F.full F.labels
  rw [Packet.T,card_sdiff_of_subset P.subset,P.big,F.full.dim] at ht
  omega

end FiveSlice

end RankCompetition.NR01.Odd.Slice
