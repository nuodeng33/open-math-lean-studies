module

public import LogRank.BraidBasis

/-! A choice of one score per response word. The actual column reads
just one of them. Every nonzero product still leaves many witnesses. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Braid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {A B : Finset Y}

def reply (f : X → Y → Bool) (l : Fin t → X) (y : Y) : Fin t → Bool := fun i => f (l i) y

def readWord (f : X → Y → Bool) (l : Fin t → X)
    (p : (Fin t → Bool) → Y → ℝ) (y : Y) := p (reply f l y) y

variable {l : Fin t → X} {p q : (Fin t → Bool) → Y → ℝ}
variable [Fintype Y]

theorem detect (hl : Preserves f W l) (hp : ∀ b, p b ∈ W) (hq : ∀ b, q b ∈ W)
    {b : Fin t → Bool} (hn : p b*q b ≠ 0) :
    Fintype.card Y ≤ charge (bitMatrix f).rank t*
      (locus (readWord f l p*readWord f l q)).card := by
  apply (hl _ (hp b) _ (hq b) hn b).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
  have he : reply f l y = b := funext hy₂
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa only [Pi.mul_apply,readWord,he] using (mem_filter.mp hy₁).2

theorem transfer (hl : Preserves f W l) (hp : ∀ b, p b ∈ W) (hq : ∀ b, q b ∈ W)
    (h : charge (bitMatrix f).rank t*(locus (readWord f l p*readWord f l q)).card <
      Fintype.card Y) : ∀ b, p b*q b = 0 := by
  intro b
  by_contra hn
  exact h.not_ge (detect hl hp hq hn)

theorem distance (hl : Preserves f W l) (hp : ∀ b, p b ∈ W) (hq : ∀ b, q b ∈ W)
    (hn : p ≠ q) :
    Fintype.card Y ≤ charge (bitMatrix f).rank t*
      (univ.filter fun y => readWord f l p y ≠ readWord f l q y).card := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hn
  let g := p-q
  have hh : ∀ b, g b ∈ W := fun b => W.sub_mem (hp b) (hq b)
  have he : g b*g b ≠ 0 := by
    obtain ⟨y,hy⟩ := Function.ne_iff.mp hb
    exact fun he => (mul_ne_zero (sub_ne_zero.mpr hy) (sub_ne_zero.mpr hy)) (congrFun he y)
  apply (detect hl hh hh he).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa [g,readWord,sub_eq_zero] using (mem_filter.mp hy).2

end LogRank.Braid
