module

public import LogRank.GlideCorrect

/-! Large score oscillation makes the rounded answer a literal.
The target is allowed to be any Boolean member of the affine row span. -/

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

open Literals

variable [Fintype Y] {p q : Fin t → Bool}

theorem predictable (hd : δ < 1/4)
    (h : ∀ b, thin (bitMatrix f).rank*(far (fun y => v y+c b) δ).card < 3*Fintype.card Y)
    (hn : Near f l v c g δ) (hs : 1/2 < c q-c p) :
    Close (bitMatrix f).rank g (fun y => step c p (reply f l y)) := by
  let A := spoil g (fun y => v y+c (reply f l y)) δ
  let R := fun b => far (fun y => v y+c b) δ
  have hh : diff g (fun y => step c p (reply f l y)) ⊆ A ∪ (R p ∪ R q) := by
    intro y hy
    by_contra hz
    obtain ⟨h₀,h₁⟩ := not_or.mp (mt mem_union.mpr hz)
    have ht : |bit (g y)-(v y+c (reply f l y))| ≤ δ :=
      le_of_not_gt fun h' => h₀ (mem_filter.mpr ⟨mem_univ _,h'⟩)
    have hl (b) (hb : y ∉ R b) : ∃ e : Bool, |bit e-(v y+c b)| < 1/4 := by
      have he : ∃ e : Bool, |bit e-(v y+c b)| ≤ δ := by
        by_contra he'
        exact hb (mem_filter.mpr ⟨mem_univ _,he'⟩)
      obtain ⟨e,he'⟩ := he
      exact ⟨e,he'.trans_lt hd⟩
    obtain ⟨i,hi⟩ := hl p (fun h' => h₁ (mem_union_left _ h'))
    obtain ⟨j,hj⟩ := hl q (fun h' => h₁ (mem_union_right _ h'))
    rw [(ordered hs hi hj).1] at hi
    exact (mem_filter.mp hy).2 (decode hi (ht.trans_lt hd)).symm
  unfold Close
  apply (Nat.mul_le_mul_left _ ((card_le_card hh).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _)))).trans_lt
  rw [mul_add,mul_add]
  have ha : thin (bitMatrix f).rank*A.card < Fintype.card Y := error_set hn
  have hb : thin (bitMatrix f).rank*(R p).card < 3*Fintype.card Y := h p
  have he : thin (bitMatrix f).rank*(R q).card < 3*Fintype.card Y := h q
  omega

def ReadsOne (f : X → Y → Bool) (l : Fin t → X) (g : Y → Bool) :=
  ∃ i, g = f (l i) ∨ g = fun y => !(f (l i) y)

theorem large [Fintype X] (hc : Stable f 1 a) (ha : 0 < a)
    (hr : 64 ≤ (bitMatrix f).rank) (hl : Windows f W l) (h₁ : 1 ∈ W) (hv : v ∈ W)
    (hd : δ < 1/4) (hg : affine f g) (he : AffineWords c) (hn : Near f l v c g δ)
    (hs : 1/2 < c q-c p) : ReadsOne f l g := by
  let _ := hc.right
  have h := counterfactual hl h₁ hv hn
  have ht := predictable hd h hn hs
  obtain ⟨i,hi⟩ := projection hr hd h he hs
  refine ⟨i,?_⟩
  rcases hi with hi | hi
  · simp only [hi] at ht
    exact .inl (correct hc ha hr hg (row f (l i)) ht)
  simp only [hi] at ht
  exact .inr (correct hc ha hr hg (complement f (l i)) ht)

end LogRank.Glide
