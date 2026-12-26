module

public import RankCompetition.NR01.ShadowBand

/-!
# Two split triangles cannot both be ears of the same hexagon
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

include M F in
theorem spaced (hf : P.Filled) (hx : P.Member x) (hy : P.Member y) (hne : x ≠ y) :
    C.num x + 12 ≤ C.num y ∨ C.num y + 12 ≤ C.num x := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨d,hd,rfl⟩ := hy
  have hne' : a ≠ d := fun e => hne (congrArg P.v e)
  rcases lt_or_gt_of_ne (C.num_inj.ne hne) with h|h
  · exact Or.inl (P.far_apart M F C hf ha hd hne' h)
  exact Or.inr (P.far_apart M F C hf hd ha hne'.symm h)

include M F C in
theorem excludes_triple (hf : P.Filled) (hk : k ∈ P.T) {Q : Packet W b} (hq : Q.Filled)
    (hsub : ∀ v : Points W b, Q.Member v → P.T.erase k ⊆ active v.val ∧ ¬P.Member v) :
    False := by
  obtain ⟨D,hd⟩ := P.band M F C hf hk
  obtain ⟨a,d,r,had,har,hdr,hL⟩ := card_eq_three.mp (Q.triangles M F C)
  have hA : a ∈ Q.L := by rw [hL]; simp
  have hD : d ∈ Q.L := by rw [hL]; simp
  have hR : r ∈ Q.L := by rw [hL]; simp
  have h1 : Q.Member (Q.v a) := ⟨_,hA,rfl⟩
  have h2 : Q.Member (Q.v d) := ⟨_,hD,rfl⟩
  have h3 : Q.Member (Q.v r) := ⟨_,hR,rfl⟩
  have hband (v : Points W b) (hv : Q.Member v) :
      0 < D.num v ∧ D.num v ≤ 14 := hd v (hsub v hv).1 (hsub v hv).2
  have := hband _ h1
  have := hband _ h2
  have := hband _ h3
  have := Q.spaced M F D hq h1 h2 (Q.center_ne hA hD had)
  have := Q.spaced M F D hq h1 h3 (Q.center_ne hA hR har)
  have := Q.spaced M F D hq h2 h3 (Q.center_ne hD hR hdr)
  omega

include M F C in
theorem excludes_edge (hf : P.Filled) (hk : k ∈ P.T)
    {Q : Packet W b} (hq : Q.Filled)
    {S : Finset I} (hsize : S.card = 3) (hs : P.T.erase k ⊆ S)
    (hx : S ⊆ active x.val) (hy : S ⊆ active y.val)
    (hx' : P.Member x) (hy' : P.Member y) (hxy : x ≠ y)
    {u v r s : Points W b} (hu : S ⊆ active u.val) (hv : S ⊆ active v.val)
    (hr : S ⊆ active r.val) (ht : S ⊆ active s.val)
    (hu' : ¬P.Member u) (hv' : ¬P.Member v) (hr' : ¬P.Member r) (ht' : ¬P.Member s)
    (huq : Q.Member u) (hvq : Q.Member v) (he : Linked u v)
    (hru : r ≠ u) (hrv : r ≠ v) (hsu : s ≠ u) (hsv : s ≠ v) (hrs : r ≠ s) :
    False := by
  obtain ⟨D,hd⟩ := P.band M F C hf hk
  have hh (a d : Points W b) (ha : S ⊆ active a.val) (hd' : S ⊆ active d.val)
      (hl : Linked a d) (hpa : ¬P.Member a) (hpd : ¬P.Member d) :
      D.num a + 12 ≤ D.num d → 0 < D.num a → D.num d ≤ 14 →
      ∀ z : Points W b, S ⊆ active z.val → ¬(D.num a < D.num z ∧ D.num z < D.num d) := by
    intro _ hp hbound z hz h
    have h1 := D.face_order F hsize ha hd' hl hz hx h.1 h.2
    have h2 := D.face_order F hsize ha hd' hl hz hy h.1 h.2
    have := P.spaced M F D hf hx' hy' hxy
    have hxa := D.num_inj.ne (show x ≠ a from fun e => hpa (e ▸ hx'))
    have hxd := D.num_inj.ne (show x ≠ d from fun e => hpd (e ▸ hx'))
    have hya := D.num_inj.ne (show y ≠ a from fun e => hpa (e ▸ hy'))
    have hyd := D.num_inj.ne (show y ≠ d from fun e => hpd (e ▸ hy'))
    unfold Wheel.num at *
    omega
  obtain ⟨hu1,hu2⟩ := hd _ (hs.trans hu) hu'
  obtain ⟨hv1,hv2⟩ := hd _ (hs.trans hv) hv'
  have := hd _ (hs.trans hr) hr'
  have := hd _ (hs.trans ht) ht'
  have := D.num_inj.ne hru
  have := D.num_inj.ne hrv
  have := D.num_inj.ne hsu
  have := D.num_inj.ne hsv
  have := D.num_inj.ne hrs
  rcases Q.spaced M F D hq huq hvq he.ne with h|h
  · have hg := hh u v hu hv he hu' hv' h hu1 hv2
    have := hg _ hr
    have := hg _ ht
    omega
  have hg := hh v u hv hu (he.reverse ((F.full.card _).trans (F.full.card _).symm))
    hv' hu' h hv1 hu2
  have := hg _ hr
  have := hg _ ht
  omega

end Packet

end RankCompetition.NR01.Odd.Slice
