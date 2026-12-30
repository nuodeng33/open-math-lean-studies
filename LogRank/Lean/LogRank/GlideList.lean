module

public import LogRank.GlideSmall

/-! The exceptional Boolean targets are fixed by the score space
alone. Their number is independent of the sizes of the two input sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Glide

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {g : Y → Bool} {δ : ℝ}
variable {l : Fin t → X} {c : (Fin t → Bool) → ℝ}

open LogRank.Bracket

variable [Fintype Y]

def listFor (f : X → Y → Bool) (W : Submodule ℝ (Y → ℝ)) :=
  univ.filter fun g => affine f g ∧ Seen f W g

theorem covered (r : ℕ) {A : Finset Y} (ha : A ⊆ region v)
    (he : thin r*(region v \ A).card < Fintype.card Y)
    (ht : thin r*(diff g (predict (region v))).card < Fintype.card Y) :
    Close r g (predict A) := by
  have hs : diff (predict A) (predict (region v)) ⊆ region v \ A := by
    intro y hy
    simp only [diff,mem_filter,predict,ne_eq,decide_eq_decide] at hy
    by_cases h : y ∈ A
    · exact (hy.2 (iff_of_true h (ha h))).elim
    exact mem_sdiff.mpr ⟨Classical.byContradiction fun hn => hy.2 (iff_of_false h hn),h⟩
  have hh := Nat.mul_le_mul_left (thin r) ((triangle g (predict A) (predict (region v))).trans
    (Nat.add_le_add_left (card_le_card hs) _))
  rw [mul_add] at hh
  unfold Close
  omega

theorem count [Fintype X] (hc : Stable f 1 a) (ha : 0 < a) (hr : 64 ≤ (bitMatrix f).rank)
    (hk : k ≤ (bitMatrix f).rank) (hp : 0 < k) (hw : finrank ℝ W ≤ k) :
    (listFor f W).card ≤ (bitMatrix f).rank^(20*k) := by
  let _ := hc.right
  obtain ⟨D,hD,h⟩ := find hr hk hp hw
  have hh (g : ↥(listFor f W)) : ∃ A : D, Close (bitMatrix f).rank g.val (predict A.val) := by
    obtain ⟨v,hv,hv'⟩ := (mem_filter.mp g.property).2.2
    obtain ⟨A,hA,ha',he⟩ := h _ hv
    exact ⟨⟨A,hA⟩,covered _ ha' he hv'⟩
  choose A hA using hh
  have hi : Function.Injective A := by
    intro g g' he
    have hx := hA g
    rw [he] at hx
    exact Subtype.ext (unique hc ha hr (mem_filter.mp g.property).2.1
      (mem_filter.mp g'.property).2.1 hx (hA g'))
  have ht := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Fintype.card_coe] at ht
  exact ht.trans hD

end LogRank.Glide
