module

public import LogRank.BraidBoolean

/-! If arbitrary affine offsets are Boolean on the full product,
a nonzero coordinate coefficient forces a literal or its complement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Braid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {A B : Finset Y}

def weight (c : Fin t → ℝ) (b : Fin t → Bool) := ∑ i, if b i then c i else 0

theorem unit_word (c : Fin t → ℝ) (i : Fin t) :
    weight c (fun j => decide (j = i)) = c i := by
  simp [weight]

theorem pair_word (c : Fin t → ℝ) {i j : Fin t} (h : i ≠ j) :
    weight c (fun z => decide (z = i ∨ z = j)) = c i + c j := by
  rw [← unit_word c i,← unit_word c j,weight,weight,weight,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z = i
  · subst z
    simp [h]
  simp [hz]

def Literal (v : Y → ℝ) (c : Fin t → ℝ) :=
  ∃ i, (∀ j, j ≠ i → c j = 0) ∧ ((v = 0 ∧ c i = 1) ∨ (v = 1 ∧ c i = -1))

theorem axis [Nonempty Y] {c : Fin t → ℝ} (h : ∀ b y, Bit (v y + weight c b))
    (hn : c ≠ 0) : Literal v c := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change c i ≠ 0 at hi
  have h₀ (y) : Bit (v y) := by simpa [weight] using h (fun _ => false) y
  have h₁ (j) (y) : Bit (v y+c j) := by rw [← unit_word c j]; exact h _ _
  have h₂ (y) : (v y = 0 ∧ c i = 1) ∨ (v y = 1 ∧ c i = -1) := by
    have he := h₀ y
    have hh := h₁ i y
    unfold Bit at he hh
    grind
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine ⟨i,fun j hj => ?_,?_⟩
  · have hx := h₁ j y
    have hy := h (fun z => decide (z = i ∨ z = j)) y
    rw [pair_word c (Ne.symm hj)] at hy
    have he := h₂ y
    unfold Bit at hx hy
    grind
  rcases h₂ y with ⟨_,ha⟩ | ⟨_,ha⟩
  · refine .inl ⟨funext fun z => ?_,ha⟩
    change v z = 0
    have := h₂ z
    grind
  refine .inr ⟨funext fun z => ?_,ha⟩
  change v z = 1
  have := h₂ z
  grind

end LogRank.Braid
