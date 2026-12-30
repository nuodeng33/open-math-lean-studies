module

public import LogRank.Growth

/-! Two messages with a specified first speaker. The first speaker can then
announce the resulting bit in the common-output protocol model. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.Mail

open LogRankConjecture
variable {X Y : Type} {a b a' b' : ℕ} {f : X → Y → Bool}

/-- Alice's first message chooses Bob's encoder. Only Alice must be able
to recover the bit from her input and Bob's reply. -/
inductive Reply (f : X → Y → Bool) (a b : ℕ) : Prop
  | mk (first : X → Fin (2^a)) (second : Fin (2^a) → Y → Fin (2^b))
      (answer : X → Fin (2^b) → Bool)
      (correct : ∀ x y, answer x (second (first x) y) = f x y) : Reply f a b

theorem Reply.computes (h : Reply f a b) : Computes f (a+b+1) := by
  obtain ⟨first,second,answer,correct⟩ := h
  choose next hd he using fun i =>
    sendRight (h := b) (Fintype.card_fin (2^b)).le (second i)
      (fun j => Protocol.sendLeft (fun x => answer x j) Protocol.leaf)
      (d := 1) (fun _ => le_rfl)
  obtain ⟨P,hP,hp⟩ := sendLeft (h := a) (Fintype.card_fin (2^a)).le first next hd
  refine ⟨P,funext fun x => funext fun y => ?_,by omega⟩
  rw [hp,he]
  exact correct x y

theorem Reply.cost_le (h : Reply f a b) : detCommComplexity f ≤ a+b+1 :=
  h.computes.cost_le

theorem Reply.pull {U V : Type} (h : Reply f a b) (l : U → X) (r : V → Y) :
    Reply (fun u v => f (l u) (r v)) a b := by
  obtain ⟨first,second,answer,correct⟩ := h
  exact ⟨first ∘ l,fun i v => second i (r v),answer ∘ l,fun u v => correct (l u) (r v)⟩

/-- Embeddings into the respective bit budgets suffice for both alphabets. -/
theorem Reply.of_labels {A B : Type} [Fintype A] [Fintype B]
    (ha : Fintype.card A ≤ 2^a) (hb : Fintype.card B ≤ 2^b)
    (first : X → A) (second : A → Y → B) (answer : X → B → Bool)
    (correct : ∀ x y, answer x (second (first x) y) = f x y) :
    Reply f a b := by
  obtain ⟨u⟩ : Nonempty (A ↪ Fin (2^a)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using ha)
  obtain ⟨v⟩ : Nonempty (B ↪ Fin (2^b)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hb)
  let z : Fin (2^b) := ⟨0,by positivity⟩
  refine ⟨u ∘ first,Function.extend u (fun i y => v (second i y)) (fun _ _ => z),
    fun x => Function.extend v (answer x) (fun _ => false),fun x y => ?_⟩
  simp only [Function.comp_apply,u.injective.extend_apply,v.injective.extend_apply,correct]

theorem Reply.mono (h : Reply f a b) (ha : a ≤ a') (hb : b ≤ b') :
    Reply f a' b' := by
  obtain ⟨first,second,answer,correct⟩ := h
  apply Reply.of_labels _ _ first second answer correct
  · rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) ha
  rw [Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) hb

end LogRank.Mail
