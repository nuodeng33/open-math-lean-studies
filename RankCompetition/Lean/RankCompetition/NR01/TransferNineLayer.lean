module

public import RankCompetition.NR01.TransferNineFullCount

/-! One class of simple five-dimensional slices covers all
three vertex counts. This class retains the needed pivot
and face connectivity properties. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine

structure Layer (W : Submodule ℝ Vector) (b : Vector) where
  dim : finrank ℝ W = 5
  ray : NoRay W
  size : Fintype.card (Points W b) ≤ 30
  simple : ∀ x : Points W b, BasisSet W (active x.val)
  escape : ∀ i (E : Finset Label), i ∉ E → E.card = 3 → ∃ a ∈ E, ∃ x : Points W b, {i,a} ⊆ active x.val
  star : ∀ x : Points W b, Star x

variable {W : Submodule ℝ Vector} {b : Vector}

theorem stars (hs : ∀ x : Points W b, BasisSet W (active x.val)) (hW : NoRay W)
    (x : Points W b) : Nonempty (Star x) := by
  obtain ⟨D, hd⟩ := directions_of_basis hs
  have he (i : Label) : ∃ (y : Points W b) (j : Label), i ∈ active x.val →
      j ∉ active x.val ∧ i ∉ active y.val ∧
      (∀ k ∈ active x.val, k ≠ i → k ∈ active y.val) ∧ j ∈ active y.val := by
    by_cases hi : i ∈ active x.val
    · obtain ⟨y, _, _, _, hy, hk, j, hj, hjx⟩ := hd.pivot hW x hi
      exact ⟨y, j, fun _ => ⟨hjx, hy, hk, hj⟩⟩
    · exact ⟨x, i, fun h => (hi h).elim⟩
  choose p a hp using he
  exact ⟨⟨p, a, fun i h => (hp i h).1, fun i h => (hp i h).2.1,
    fun i h => (hp i h).2.2.1, fun i h => (hp i h).2.2.2⟩⟩

def layer (F : NineSlice W b) : Layer W b where
  dim := F.full.dim
  ray := F.ray
  size := F.full.size.le
  simple := F.full.simple
  escape i E _ he := by
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < E.card)
    exact ⟨a,ha,F.full.cover _ ((card_insert_le _ _).trans (by rw [card_singleton]))⟩
  star := F.star

def genericLayer (hg : Generic W b) (hr : NoRay W) (hd : finrank ℝ W = 5)
    (hc : 25 ≤ Fintype.card (Points W b)) : Layer W b where
  dim := hd
  ray := hr
  size := (hg.nine_count hr (Fintype.card_fin 9) hd).1
  simple x := hg.basis x.property
  escape := escape (limited hg hr hd hc).2.1
  star x := Classical.choice (stars (fun y => hg.basis y.property) hr x)

namespace Layer

variable (F : Layer W b) {x y : Points W b} {i j : Label}

include F in
lemma card (x : Points W b) : (active x.val).card = 5 := (F.simple x).card.trans F.dim

abbrev next (x : Points W b) (i : Label) := (F.star x).next i

abbrev add (x : Points W b) (i : Label) := (F.star x).entered i

theorem enters (hi : i ∈ active x.val) : F.add x i ∉ active x.val :=
  (F.star x).enters i hi

theorem omits (hi : i ∈ active x.val) : i ∉ active (F.next x i).val :=
  (F.star x).omits i hi

theorem keeps (hi : i ∈ active x.val) (hj : j ∈ active x.val) (hne : j ≠ i) :
    j ∈ active (F.next x i).val := (F.star x).kept _ hi _ hj hne

theorem linked (hi : i ∈ active x.val) : Linked x (F.next x i) :=
  ⟨i,hi,F.omits hi,(F.star x).kept i hi⟩

theorem unique (hi : i ∈ active x.val) (hy : i ∉ active y.val)
    (hk : ∀ j ∈ active x.val, j ≠ i → j ∈ active y.val) : F.next x i = y :=
  same_ray hi (F.omits hi) hy ((F.star x).kept _ hi) hk

theorem exchange (hi : i ∈ active x.val) :
    active (F.next x i).val = insert (F.add x i) ((active x.val).erase i) := by
  symm
  apply eq_of_subset_of_card_le
  · apply insert_subset ((F.star x).adds i hi)
    exact fun _ h => F.keeps hi (mem_erase.mp h).2 (mem_erase.mp h).1
  · have hn : F.add x i ∉ (active x.val).erase i :=
      fun h => F.enters hi (mem_erase.mp h).2
    rw [card_insert_of_notMem hn, card_erase_add_one hi, F.card, F.card]

theorem back (hi : i ∈ active x.val) : F.next (F.next x i) (F.add x i) = x := by
  apply F.unique ((F.star x).adds _ hi) (F.enters hi)
  intro k hk hne
  rw [F.exchange hi] at hk
  exact (mem_erase.mp ((mem_insert.mp hk).resolve_left hne)).2

/-- Following all pivots that stay in a fixed face visits the whole face. -/
theorem face_induction {S : Finset Label} (P : Points W b → Prop)
    (hx : S ⊆ active x.val) (hpx : P x)
    (step : ∀ z : Points W b, S ⊆ active z.val → P z →
      ∀ k ∈ active z.val, k ∉ S → P (F.next z k))
    (hy : S ⊆ active y.val) : P y := by
  obtain ⟨D,hd⟩ := directions_of_basis F.simple
  obtain ⟨f,hf⟩ := hd.objective
  have max (R : Points W b → Prop) (z : Points W b) (hz : S ⊆ active z.val) (hr : R z)
      (closed : ∀ v : Points W b, S ⊆ active v.val → R v →
        ∀ k ∈ active v.val, k ∉ S → R (F.next v k)) :
      ∃ v : Points W b, R v ∧ incoming D f v ⊆ S ∧ S ⊆ active v.val := by
    let options := univ.filter fun v : Points W b => R v ∧ S ⊆ active v.val
    obtain ⟨v,hv,hm⟩ := options.exists_max_image (fun w => f w.val)
      ⟨z,mem_filter.mpr ⟨mem_univ _,hr,hz⟩⟩
    obtain ⟨hR,hS⟩ := (mem_filter.mp hv).2
    refine ⟨v,hR,?_,hS⟩
    intro k hk
    obtain ⟨hkv,hpos⟩ := mem_filter.mp hk
    by_contra hn
    obtain ⟨w,t,ht,he,hw,hkeep,_⟩ := hd.pivot F.ray v hkv
    have hsw : S ⊆ active w.val := fun _ hs => hkeep _ (hS hs) fun e => hn (e ▸ hs)
    have hRw : R w := F.unique hkv hw hkeep ▸ closed v hS hR k hkv hn
    have hle := hm w (mem_filter.mpr ⟨mem_univ _,hRw,hsw⟩)
    rw [he,map_add,map_smul,smul_eq_mul] at hle
    exact (lt_add_of_pos_right _ (mul_pos ht hpos)).not_ge hle
  by_contra hny
  obtain ⟨v,hv,hs⟩ := max P x hx hpx step
  obtain ⟨w,hw,ht⟩ := max (fun u => ¬P u) y hy hny (by
    intro z hz hn k hk hks hp
    have hS : S ⊆ active (F.next z k).val :=
      fun _ h => F.keeps hk (hz h) fun e => hks (e ▸ h)
    have he := step _ hS hp (F.add z k) ((F.star z).adds k hk)
      (fun h => F.enters hk (hz h))
    rw [F.back hk] at he
    exact hn he)
  exact hw ((hd.partition hf F.ray S ⟨x,hx⟩).unique hs ht ▸ hv)

end Layer

end RankCompetition.NR01.Odd.Nine
