module

public import LogRank.GlideLeak

/-! Failure of the binary test is a union of three open intervals.
Each is visible through two strict linear inequalities. -/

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

open LogRank.Bracket Literals
variable [Fintype Y]

theorem counterfactual (hl : Windows f W l) (h₁ : 1 ∈ W) (hv : v ∈ W)
    (hn : Near f l v c g δ) (b : Fin t → Bool) :
    thin (bitMatrix f).rank*(far (fun y => v y+c b) δ).card < 3*Fintype.card Y := by
  let p := fun y => -v y+(-δ-c b)
  let q := fun y => v y+(c b-δ)
  let u := fun y => -v y+(1-δ-c b)
  let z := fun y => v y+(c b-1-δ)
  have hp : p ∈ W := offset h₁ (W.neg_mem hv) _
  have hq : q ∈ W := offset h₁ hv _
  have hu : u ∈ W := offset h₁ (W.neg_mem hv) _
  have hz : z ∈ W := offset h₁ hv _
  have h₀ := rare hl hn b hp hp (by
    intro y he _ a
    apply lt_of_lt_of_le _ (le_abs_self _)
    dsimp [p] at he
    cases a <;> norm_num [bit] <;> linarith)
  have h₂ := rare hl hn b hq hu (by
    intro y he he' a
    dsimp [q] at he
    dsimp [u] at he'
    cases a
    · apply lt_of_lt_of_le _ (neg_le_abs _)
      norm_num [bit]
      linarith
    apply lt_of_lt_of_le _ (le_abs_self _)
    norm_num [bit]
    linarith)
  have h₃ := rare hl hn b hz hz (by
    intro y he _ a
    apply lt_of_lt_of_le _ (neg_le_abs _)
    dsimp [z] at he
    cases a <;> norm_num [bit] <;> linarith)
  have hh : far (fun y => v y+c b) δ ⊆ (region p ∩ region p) ∪
      ((region q ∩ region u) ∪ (region z ∩ region z)) := by
    intro y hy
    have h := (mem_filter.mp hy).2
    have hm : ¬ |bit false - (v y+c b)| ≤ δ := fun h' => h ⟨_,h'⟩
    have ht : ¬ |bit true - (v y+c b)| ≤ δ := fun h' => h ⟨_,h'⟩
    norm_num [bit,abs_le] at hm ht
    simp only [mem_union,mem_inter,in_region,p,q,u,z]
    grind
  have hc := Nat.mul_le_mul_left (thin (bitMatrix f).rank) ((card_le_card hh).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _)))
  rw [mul_add,mul_add] at hc
  omega

end LogRank.Glide
