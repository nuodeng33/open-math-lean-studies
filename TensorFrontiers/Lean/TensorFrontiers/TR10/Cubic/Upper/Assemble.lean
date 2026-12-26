module

public import TensorFrontiers.TR10.Cubic.Upper.Stars
public import TensorFrontiers.TR10.Cubic.Upper.Extension

/-! Assemble the local primitive certificates, handling the auxiliary labels by extension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

variable {α κ γ : Type} [Fintype γ] [Fintype α] [Fintype κ]
variable {p : κ → α → ℂ} {tag : α → Option γ} {P : γ → α → α → ℂ}
  {h w : γ → κ → α → ℂ} {c : κ → ℂ}

omit [Fintype α] [Fintype κ] in
theorem coherent_const (p : κ → α → ℂ) (s : κ → ℂ) :
    Coherent p (fun u _ => s u) := by
  intro i j k
  exact ⟨0, 0, by intros; simp⟩

def Fits (X Y : κ → α → Jet) (i : α) : Prop :=
  ∀ u, (∀ j, Same (X u j) (Y u j)) ∨ (Null (X u i) ∧ Null (Y u i))

def Offers (c : κ → ℂ) (X : κ → α → Jet) (i j k : α) : Prop :=
  ∃ (q h : κ → α → ℂ) (L : α → α → Jet),
    cubes c q = 0 ∧ Coherent q h ∧
    ∀ u, Matches (X u i) (X u j) (X u k)
      (frame q h L u i) (frame q h L u j) (frame q h L u k)

theorem Primitives.ordinary_fit (H : Primitives p tag P h w) (hp : cubes c p = 0)
    {i : α} (hi : tag i = none) :
    ∃ (q d : κ → α → ℂ) (L : α → α → Jet), cubes c q = 0 ∧ Coherent q d ∧
      Fits (primitiveJets P p h w) (frame q d L) i := by
  rcases H.ordinary i hi with ⟨g,z,s,d,he⟩ | ⟨a, ha⟩
  · refine ⟨p, _, rowsCommon P g z, hp, coherent_const p (fun u => ∑ a, s u a), ?_⟩
    intro u
    by_cases hu : p u i = 0
    · exact Or.inr ⟨H.null_ordinary hi hu, H.common_null hi hu g z _⟩
    exact Or.inl (H.common_match g z (s u) (d u) (he u hu).1 (he u hu).2)
  · refine ⟨mask tag a p, h a, rowsSingle P a, mask_cubes hp tag a, H.coherent a, ?_⟩
    intro u
    by_cases hu : p u i = 0
    · exact Or.inr ⟨H.null_ordinary hi hu, H.single_null hi hu a⟩
    exact Or.inl (H.single_match ha hu)

theorem Primitives.offers_ordinary (H : Primitives p tag P h w) (hp : cubes c p = 0)
    {i j k : α} {a : α} (ha : tag a = none) (hm : a = i ∨ a = j ∨ a = k) :
    Offers c (primitiveJets P p h w) i j k := by
  obtain ⟨q,d,L,hq,hd,hf⟩ := H.ordinary_fit hp ha
  refine ⟨q,d,L,hq,hd,?_⟩
  intro u
  rcases hf u with hs | hz
  · exact Or.inr (Or.inl ⟨hs i,hs j,hs k⟩)
  right; right
  rcases hm with rfl | rfl | rfl
  · exact Or.inl hz
  · exact Or.inr (Or.inl hz)
  · exact Or.inr (Or.inr hz)

theorem Primitives.offers_same (H : Primitives p tag P h w) (hp : cubes c p = 0)
    {i j k : α} {a : γ} (hi : tag i = some a) (hj : tag j = some a)
    (hk : tag k = some a) : Offers c (primitiveJets P p h w) i j k := by
  refine ⟨mask tag a p, h a, rowsSingle P a, mask_cubes hp tag a, H.coherent a, ?_⟩
  intro u
  by_cases hz : p u i = 0 ∧ p u j = 0 ∧ p u k = 0
  · left
    rw [H.single_zero, H.single_zero, H.single_zero]
    exact ⟨hz.1,hz.2.1,hz.2.2,hz⟩
  right; left
  have he : ∃ b, tag b = some a ∧ p u b ≠ 0 := by
    by_contra hn
    exact hz ⟨by by_contra hh; exact hn ⟨i,hi,hh⟩,
      by by_contra hh; exact hn ⟨j,hj,hh⟩,
      by by_contra hh; exact hn ⟨k,hk,hh⟩⟩
  obtain ⟨b, hb, hbu⟩ := he
  have hg := H.single_match (H.special b a hb) hbu
  exact ⟨hg i, hg j, hg k⟩

omit [Fintype κ] in
theorem frame_empty (u : κ) (i : α) :
    frame (0 : κ → α → ℂ) 0 (0 : α → α → Jet) u i = 0 := by
  simp [frame]

theorem Primitives.offers_other (H : Primitives p tag P h w)
    {i j k : α} {a b d : γ} (hi : tag i = some a) (hj : tag j = some b)
    (hk : tag k = some d) (hd : ¬(a = b ∧ a = d)) :
    Offers c (primitiveJets P p h w) i j k := by
  refine ⟨0,0,0,by funext i j k; simp [cubes,tri],coherent_const _ 0,?_⟩
  intro u
  rw [frame_empty,frame_empty,frame_empty]
  have hn : Null 0 := by intro r _; rfl
  by_cases hx : p u i = 0
  · by_cases hy : p u j = 0
    · by_cases hz : p u k = 0
      · exact Or.inl ⟨hx,hy,hz,rfl,rfl,rfl⟩
      right; right
      by_cases hdi : d = a
      · have hdb : d ≠ b := by intro hb; exact hd ⟨hdi.symm.trans hb,hdi.symm⟩
        exact Or.inr (Or.inl ⟨H.null_other hk hj hdb hz,hn⟩)
      exact Or.inl ⟨H.null_other hk hi hdi hz,hn⟩
    right; right
    by_cases hbi : b = a
    · have hbd : b ≠ d := by intro he; exact hd ⟨hbi.symm,hbi.symm.trans he⟩
      exact Or.inr (Or.inr ⟨H.null_other hj hk hbd hy,hn⟩)
    exact Or.inl ⟨H.null_other hj hi hbi hy,hn⟩
  right; right
  by_cases hab : a = b
  · have had : a ≠ d := by intro he; exact hd ⟨hab,he⟩
    exact Or.inr (Or.inr ⟨H.null_other hi hk had hx,hn⟩)
  exact Or.inr (Or.inl ⟨H.null_other hi hj hab hx,hn⟩)

theorem Primitives.models (H : Primitives p tag P h w) (hp : cubes c p = 0) :
    HasModels α c (primitiveJets P p h w) := by
  intro i j k
  cases hi : tag i with
  | none => exact H.offers_ordinary hp hi (Or.inl rfl)
  | some a =>
    cases hj : tag j with
    | none => exact H.offers_ordinary hp hj (Or.inr (Or.inl rfl))
    | some b =>
      cases hk : tag k with
      | none => exact H.offers_ordinary hp hk (Or.inr (Or.inr rfl))
      | some d =>
        by_cases he : a = b ∧ a = d
        · obtain ⟨rfl,rfl⟩ := he
          exact H.offers_same hp hi hj hk
        exact H.offers_other hi hj hk he

theorem Primitives.upper (H : Primitives p tag P h w) (hp : cubes c p = 0)
    (hc : ∀ t, c t ≠ 0) {n : ℕ} (e : Fin n ≃ α ⊕ κ) :
    let T := encode e (Normalize.extend (core c p (variation P p h) (variation P p w)) p)
    Border T (Fintype.card κ) ∧ Symmetric T :=
  border_extend e _ _ _ _ hc (H.models hp)

end TensorFrontiers.TR10.Cubic.Upper
