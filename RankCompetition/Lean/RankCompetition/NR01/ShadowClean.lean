module

public import RankCompetition.NR01.ShadowPairing

/-!
# A simplex surviving one unmarked vertex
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

variable {p : I → I} {B : Finset I}

/-- Once two labels of the distant set are fixed, the whole three-face is
forced to use the same matching. -/
theorem fits_pair (hp : Function.Involutive p) (hx : F.Uses p x)
    (h0 : 3 ≤ (active x.val ∩ B).card)
    (hall : ∀ v : Points W b, 3 ≤ (active v.val ∩ B).card → F.Distinct v)
    (hi : i ∈ active x.val) (hib : i ∈ B) (hpi : p i ∉ B)
    (hj : j ∈ B) (hne : i ≠ j) (yi : i ∈ active y.val) (yj : j ∈ active y.val) :
    Fits p (active y.val) := by
  let S : Finset I := {i,j}
  have hs : S ⊆ B := insert_subset hib (singleton_subset_iff.mpr hj)
  have hc : S.card = 2 := by simp [S,hne]
  have ex : ∃ v : Points W b, S ⊆ active v.val ∧ Fits p (active v.val) := by
    by_cases hjx : j ∈ active x.val
    · exact ⟨x,insert_subset hi (singleton_subset_iff.mpr hjx),hx.1⟩
    have hpj := (hx.1 j).mpr hjx
    have he : active (F.next x (p j)).val = insert j ((active x.val).erase (p j)) := by
      rw [F.exchange hpj,hx.2 _ hpj,hp j]
    refine ⟨F.next x (p j),?_,?_⟩
    · have hip : i ≠ p j := fun e => hpi (by rw [e,hp j]; exact hj)
      exact insert_subset (F.keeps hpj hi hip) (singleton_subset_iff.mpr
        (by rw [he]; exact mem_insert_self _ _))
    rw [F.exchange hpj,hx.2 _ hpj]
    exact hx.1.flip hp hpj
  obtain ⟨v,hv,hf⟩ := ex
  refine F.face_induction (fun w => Fits p (active w.val)) hv hf ?_
    (insert_subset yi (singleton_subset_iff.mpr yj))
  intro w hw hg k hk hn
  let A := insert (p k) ((active w.val).erase k)
  have hfA : Fits p A := hg.flip hp hk
  have hA : S ⊆ A := fun _ hl => mem_insert_of_mem
    (mem_erase.mpr ⟨fun e => hn (e ▸ hl),hw hl⟩)
  have h2 : 2 ≤ (A ∩ B).card := hc ▸ card_le_card (subset_inter hA hs)
  obtain ⟨u,hu⟩ := F.realize hp hx h0 hall hfA h2
  have hnu : k ∉ active u.val := by
    have hkp : k ≠ p k := fun e => (hg k).mp (e ▸ hk) hk
    rw [hu]
    simp [A,hkp]
  have eq : F.next w k = u := F.unique hk hnu (by
    intro l hl ne
    rw [hu]
    exact mem_insert_of_mem (mem_erase.mpr ⟨ne,hl⟩))
  rw [eq,hu]
  exact hfA

include F in
theorem repeat_deep {n : ℕ} (M : Picture n W b) (z : Points W b) :
    ∃ v : Points W b, 3 ≤ (active v.val ∩ (active z.val)ᶜ).card ∧ ¬F.Distinct v := by
  let B := (active z.val)ᶜ
  by_contra! hall
  obtain ⟨w,hw⟩ := F.deep z
  obtain ⟨p,hp,hg⟩ := F.pairing (hall _ hw)
  have hex : ∃ a ∈ active w.val ∩ B, p a ∉ B := by
    by_contra! h
    have hsub : (active w.val ∩ B).image p ⊆ B \ (active w.val ∩ B) := by
      intro t ht
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
      have hkw := (mem_inter.mp hk).1
      exact mem_sdiff.mpr ⟨h k hk,fun hh => (hg.1 k).mp (mem_inter.mp hh).1 hkw⟩
    have hle := card_le_card hsub
    rw [card_image_of_injective _ hp.injective,card_sdiff_of_subset inter_subset_right] at hle
    have hc : B.card = 5 := by unfold B; rw [card_compl,F.labels,F.full.card]
    change 3 ≤ (active w.val ∩ B).card at hw
    omega
  obtain ⟨a,ha,hpa⟩ := hex
  obtain ⟨haw,hab⟩ := mem_inter.mp ha
  have haz : p a ∈ active z.val := by simpa [B] using hpa
  obtain ⟨v,hva,hvp,hnot⟩ := F.pair_leaves M z (mem_compl.mp hab) haz
  apply hnot
  intro t ht
  by_cases e : t = a
  · exact mem_insert.mpr (Or.inl e)
  by_contra hn
  have htb : t ∈ B := mem_compl.mpr (fun h => hn (mem_insert_of_mem h))
  have hf := F.fits_pair hp hg hw hall haw hab hpa htb (Ne.symm e) hva ht
  exact (hf a).mp hvp hva

include F in
theorem clean {n : ℕ} (M : Picture n W b)
    (z : Points W b) (hm : ∀ v, v ≠ z → v ∈ M.marks) :
    ∃ P : Packet W b, P.Marked M := by
  obtain ⟨w,hw,hf⟩ := F.repeat_deep M z
  obtain ⟨P,a,ha,hU⟩ := F.packet_of_repeat hf
  let B := (active z.val)ᶜ
  have hzero : (active z.val ∩ B).card = 0 := by simp [B]
  refine ⟨P,?_⟩
  intro l hl
  have h2 : 2 ≤ (active (P.v l).val ∩ B).card := by
    have hsub : active w.val ∩ B ⊆ insert l (active (P.v l).val ∩ B) := by
      intro k hk
      by_cases e : k = l
      · exact mem_insert.mpr (Or.inl e)
      obtain ⟨hkw,hkB⟩ := mem_inter.mp hk
      apply mem_insert_of_mem
      refine mem_inter.mpr ⟨?_,hkB⟩
      rw [P.act _ hl,hU]
      exact mem_erase.mpr ⟨e,mem_insert_of_mem hkw⟩
    have hle := (card_le_card hsub).trans (card_insert_le _ _)
    change 3 ≤ (active w.val ∩ B).card at hw
    omega
  constructor
  · apply hm
    intro h
    rw [h] at h2
    omega
  intro u hu
  apply hm
  rintro rfl
  have := loses_one (B := B) hu
  omega

end FiveSlice

end RankCompetition.NR01.Odd.Slice
