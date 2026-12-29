module

public import LogRank.VolumeInduct

/-! A localized nuclear norm test on actual submatrices. No condition on arbitrary input distributions is used. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


open Subtable
variable {g : X → Y → Bool} {L : ℝ}

def Access (g : X → Y → Bool) (q : ℕ) (L : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (l : I ↪ X) (e : J ↪ Y),
    ∃ (U : Finset I) (V : Finset J), Fintype.card I ≤ 2^q * U.card ∧
      Fintype.card J ≤ 2^q * V.card ∧
      nuclear (Paths.signed (cut (fun i j => g (l i) (e j)) U V)) ≤
        areaRoot ↥U ↥V * L

theorem min_access [Fintype Y] (h : Minors (Paths.signed g) L) (hl : 0 ≤ L)
    (hr : (Paths.signed g).rank ≤ r) : Access g 0 (8*L*height r) := by
  intro I J _ _ _ _ l e
  let f := fun i j => g (l i) (e j)
  let S := cut f univ univ
  let x := (Function.Embedding.subtype (fun i : I => i ∈ univ)).trans l
  let y := (Function.Embedding.subtype (fun j : J => j ∈ univ)).trans e
  refine ⟨univ,univ,by simp,by simp,?_⟩
  have hx : Minors (Paths.signed S) L := h.restrict x y
  exact hx.trace hl ((rank_submatrix_le (Paths.signed g) x y).trans hr)

variable [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
theorem shrink {A : Finset X} {B : Finset Y}
    (h : 0 < L) (ha : A.Nonempty) (hb : B.Nonempty)
    (hl : nuclear (Paths.signed (cut g A B)) ≤ areaRoot ↥A ↥B * L) :
    ∃ (U : Finset X) (V : Finset Y), A.card ≤ 2*U.card ∧ B.card ≤ 2*V.card ∧
      Blend.Price (Paths.signed (cut g U V)) (2*L) := by
  let _ := ha.to_subtype
  let _ := hb.to_subtype
  obtain ⟨U,V,hu,hv,he⟩ := clip (Paths.signed (cut g A B)) h hl
  have back {Z : Type} {S : Finset Z} (W : Finset ↥S) :
      ∃ e : ↥(ambient W) → ↥W, ∀ i, (e i).val.val = i.val := by
    have hx (i : ↥(ambient W)) : ∃ v : ↥W, v.val.val = i.val := by
      obtain ⟨w,hw,hw'⟩ := mem_ambient.mp i.property
      exact ⟨⟨w,hw⟩,hw'⟩
    exact Classical.axiomOfChoice hx
  obtain ⟨l,hl'⟩ := back U
  obtain ⟨e,he'⟩ := back V
  refine ⟨ambient U,ambient V,by simpa using hu,by simpa using hv,?_⟩
  change Blend.Price (Paths.signed (cut (cut g A B) U V)) _ at he
  have ht := he.pull l e
  simp only [cut,hl',he'] at ht
  exact ht

end LogRank.Volume
