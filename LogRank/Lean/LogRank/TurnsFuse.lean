module

public import LogRank.TurnsCode

/-! Sending a block name and combining two consecutive local choices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

variable {l : List ℕ} {I : Type}

theorem lead [Fintype I] (ht : Fintype.card I ≤ 2^w) (p : X → I) (g : I → Y → X → Bool)
    (hg : ∀ i, Play l (g i)) (he : ∀ x y, g (p x) y x = f x y) :
    Play (w::l) f := by
  obtain ⟨e⟩ : Nonempty (I ↪ Fin (2^w)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using ht)
  let u := Function.extend e g (fun _ _ _ => false)
  refine Play.send (e ∘ p) u ?_ ?_
  · intro i
    by_cases h : ∃ a, e a = i
    · obtain ⟨a,rfl⟩ := h
      rw [show u (e a) = g a from e.injective.extend_apply ..]
      exact hg a
    · unfold u
      rw [Function.extend_apply' _ _ _ h]
      exact Play.const _ _
  · intro x y
    rw [Function.comp_apply,show u (e (p x)) = g (p x) from e.injective.extend_apply ..]
    exact he x y

theorem take_step (h : Play (w::l) f) :
    ∃ (p : X → Fin (2^w)) (g : Fin (2^w) → Y → X → Bool),
      (∀ i, Play l (g i)) ∧ ∀ x y, g (p x) y x = f x y := by
  cases h with
  | send p g hn he => exact ⟨p,g,hn,he⟩

/-- The first speaker can send the chosen block and the first message
of the associated protocol without an intervening reply. -/
theorem fuse [Fintype I] (ht : Fintype.card I ≤ 2^a) (p : X → I)
    (g : I → X → Y → Bool) (hg : ∀ i, Play (w::l) (g i))
    (he : ∀ x y, g (p x) x y = f x y) : Play ((a+w)::l) f := by
  choose c F hF hc using fun i => take_step (hg i)
  have hh : Fintype.card (I × Fin (2^w)) ≤ 2^(a+w) := by
    rw [Fintype.card_prod,Fintype.card_fin,pow_add]
    exact Nat.mul_le_mul_right _ ht
  refine lead hh (fun x => (p x,c (p x) x)) (fun i => F i.1 i.2)
    (fun i => hF i.1 i.2) ?_
  exact fun x y => (hc (p x) x y).trans (he x y)

end LogRank.Turns
