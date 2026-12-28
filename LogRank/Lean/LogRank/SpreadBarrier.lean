module

public import LogRank.SpreadLookup

/-! A strict barrier for all column extensions, even with arbitrary auxiliary input sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture

variable {n k : ℕ}

theorem witnesses (p : InputL n → A) (hp : Fintype.card A < 2^n) (i : Fin n) :
    ∃ a b : Fin n → Bool, ∃ j : Fin n, p (i,a) = p (i,b) ∧ a j ≠ b j := by
  by_contra! h
  have hi : Function.Injective (fun a : Fin n → Bool => p (i,a)) :=
    fun a b e => funext fun j => h a b j e
  exact hp.not_ge (by simpa using Fintype.card_le_of_injective _ hi)

theorem label_pair {X Y P Q : Type} {f : X → Y → Bool}
    {p : X → P} {q : Y → Q} {u : X → Q → ZMod 2} {v : P → Y → ZMod 2}
    (he : ∀ x y, word f y x = u x (q y) + v (p x) y)
    {x x' : X} {y y' : Y} (hp : p x = p x') (hq : q y = q y') :
    f x y = f x' y ↔ f x y' = f x' y' := by
  have h (z : Y) : (f x z = f x' z) ↔ word f z x = word f z x' :=
    Translates.value_injective.eq_iff.symm
  rw [h,h,he,he,he,he,hp,hq,add_left_inj,add_left_inj]

theorem lookup_lower (hn : 0 < n) (h : Divided (lookup (n := n)) k) : 2^n ≤ k := by
  obtain ⟨P,Q,iP,iQ,p,q,u,v,hc,he⟩ := h
  have hp : 0 < Fintype.card P :=
    Fintype.card_pos_iff.mpr ⟨p (⟨0,hn⟩,fun _ => false)⟩
  have hq : 0 < Fintype.card Q :=
    Fintype.card_pos_iff.mpr ⟨q (fun _ => none)⟩
  rcases le_or_gt (2^n) (Fintype.card P) with ht|ht
  · exact ht.trans ((Nat.le_mul_of_pos_right _ hq).trans hc)
  choose a b j hs hd using witnesses p ht
  let col (t : Fin n → Bool) (i : Fin n) := if t i then some (j i) else none
  have hi : Function.Injective (fun t => q (col t)) := by
    intro t t' h₀
    funext i
    have hu := label_pair (p := p) (q := q) (u := u) (v := v) he (hs i)
      (show q (col t) = q (col t') from h₀)
    cases h₁ : t i <;> cases h₂ : t' i <;>
      simp [lookup,col,h₁,h₂,hd i] at hu ⊢
  have hl : 2^n ≤ Fintype.card Q := by simpa using Fintype.card_le_of_injective _ hi
  exact hl.trans ((Nat.le_mul_of_pos_left _ hp).trans hc)

/-- Communication remains logarithmic in the side length, whereas even
the best extension must have high sign rank, high doubling, or a high
mean number of distinct derivative columns, depending on the model. -/
theorem barrier (hn : 0 < n) :
    (commMatrix (lookup (n := n))).rank = n*n ∧
    detCommComplexity (lookup (n := n)) ≤ height n + (height (n+1) + 1) ∧
    ∀ k > 0, Extended (lookup (n := n)) k ∨ Completed (lookup (n := n)) k →
      2^n ≤ k^516 := by
  refine ⟨lookup_rank _,lookup_cost _,?_⟩
  intro k hk h
  exact lookup_lower hn (h.elim Extended.split (fun e => e.split hk))

end LogRank.Spread
