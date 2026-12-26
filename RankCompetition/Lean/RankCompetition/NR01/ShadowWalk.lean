module

public import RankCompetition.NR01.ShadowPacket

/-!
# Walking through a simple five-dimensional slice
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

/-- The two incidence assumptions on the ten labels, with pivots chosen once. -/
structure FiveSlice (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) where
  full : FullFive W b
  ray : NoRay W
  labels : Fintype.card I = 10
  star : ∀ x : Points W b, Star x

theorem pos_of_off {x : Points W b} {i : I} (h : i ∉ active x.val) :
    0 < x.val i := (x.property.1.2 i).lt_of_ne fun e => h (mem_active.mpr e.symm)

namespace FiveSlice

variable (F : FiveSlice W b) {x y : Points W b} {i j : I}

abbrev next (x : Points W b) (i : I) := (F.star x).next i

abbrev add (x : Points W b) (i : I) := (F.star x).entered i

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
    rw [card_insert_of_notMem hn, card_erase_add_one hi, F.full.card, F.full.card]

theorem off_next (hi : i ∈ active x.val) (hj : j ∉ active x.val)
    (hne : j ≠ F.add x i) : j ∉ active (F.next x i).val := by
  rw [F.exchange hi]
  exact fun h => hj (mem_erase.mp ((mem_insert.mp h).resolve_left hne)).2

theorem add_of_new (hi : i ∈ active x.val) (hj : j ∉ active x.val)
    (hy : j ∈ active (F.next x i).val) : F.add x i = j := by
  rw [F.exchange hi] at hy
  exact ((mem_insert.mp hy).resolve_right fun h => hj (mem_erase.mp h).2).symm

theorem back (hi : i ∈ active x.val) : F.next (F.next x i) (F.add x i) = x := by
  apply F.unique ((F.star x).adds _ hi) (F.enters hi)
  intro k hk hne
  rw [F.exchange hi] at hk
  exact (mem_erase.mp ((mem_insert.mp hk).resolve_left hne)).2

theorem back_add (hi : i ∈ active x.val) : F.add (F.next x i) (F.add x i) = i :=
  F.add_of_new ((F.star x).adds _ hi) (F.omits hi) (by rw [F.back hi]; exact hi)

/-- Following all pivots that stay in a fixed face visits the whole face. -/
theorem face_induction {S : Finset I} (P : Points W b → Prop)
    (hx : S ⊆ active x.val) (hpx : P x)
    (step : ∀ z : Points W b, S ⊆ active z.val → P z →
      ∀ k ∈ active z.val, k ∉ S → P (F.next z k))
    (hy : S ⊆ active y.val) : P y := by
  obtain ⟨D,hd⟩ := directions_of_basis F.full.simple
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

end FiveSlice

end RankCompetition.NR01.Odd.Slice
