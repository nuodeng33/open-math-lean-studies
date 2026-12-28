module

public import LogRank.ShiftBits

/-! A simultaneous exact code on an ordered subword grid. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


variable {T : I → Y → Y} {f : X → Y → Bool}

omit [Fintype I] [Fintype X] [Fintype Y] in
theorem lift_agree {a b : X} (i : I) (L : List I) (y : Y)
    (ha : ∀ z ∈ grid T L y, f a z = f b z)
    (hb : ∀ z ∈ grid T L y, change (T i) f a z = change (T i) f b z) :
    ∀ z ∈ grid T (i::L) y, f a z = f b z := by
  intro z hz
  rw [grid,mem_union] at hz
  rcases hz with hz|hz
  · exact ha z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  have he := hb w hw
  rw [change,change,ha w hw] at he
  cases hc : f b w <;> simpa [hc] using he

omit [Fintype I] [Fintype X] [Fintype Y] in
/-- Encode all values on the grid by recording the shorter list's values
and the difference for its one-step translate. -/
theorem describe (L : List I) (y : Y) (hd : FixedDegree T d f) :
    ∃ (Z : Type) (_ : Fintype Z) (code : X → Z),
      Fintype.card Z = 2 ^ bits L.length d ∧
      ∀ a b, code a = code b → ∀ z ∈ grid T L y, f a z = f b z := by
  induction L generalizing f d with
  | nil =>
    refine ⟨Bool,inferInstance,fun a => f a y,by simp [no_maps],?_⟩
    intro a b he z hz
    have hz' : z = y := by simpa [grid] using hz
    exact hz' ▸ he
  | cons i L ih =>
    cases d with
    | zero =>
      rw [FixedDegree] at hd
      refine ⟨Bool,inferInstance,fun a => f a y,by simp [no_changes],?_⟩
      exact fun a b he z _ => (hd a z y).trans (he.trans (hd b y z))
    | succ d =>
      obtain ⟨V,hv,u,hc,hu⟩ := ih hd
      rw [FixedDegree] at hd
      obtain ⟨W,hw,v,he,hv'⟩ := ih (hd i)
      refine ⟨V × W,inferInstance,fun a => (u a,v a),?_,?_⟩
      · rw [Fintype.card_prod,hc,he,List.length_cons,bit_step,pow_add]
      intro a b h
      exact lift_agree i L y (hu a b (congrArg Prod.fst h)) (hv' a b (congrArg Prod.snd h))

omit [Fintype I] in
theorem count_grid (L : List I) (y : Y) (hd : FixedDegree T d f)
    (he : ∀ a b, (∀ z ∈ grid T L y, f a z = f b z) → f a = f b) :
    profiles f ≤ 2 ^ bits L.length d := by
  obtain ⟨Z,hz,code,hc,hu⟩ := describe L y hd
  let g (r : Set.range f) := code (Classical.choose r.property)
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    exact (Classical.choose_spec a.property).symm.trans
      ((he _ _ (hu _ _ hab)).trans (Classical.choose_spec b.property))
  exact (Fintype.card_le_of_injective _ hg).trans_eq hc

end LogRank.Translates
