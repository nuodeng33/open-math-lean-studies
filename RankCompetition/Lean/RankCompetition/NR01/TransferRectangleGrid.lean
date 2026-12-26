module

public import RankCompetition.NR01.TransferCorners

/-! Three rows of three distinct positions cannot have all nine
coordinate rectangles. Any two rows would have opposite orientations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {n r : ℕ} {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {A : Fin n → Finset (Fin r)}
  {p q : Fin 3 → Fin n} {x y z a b c : Fin n}

lemma Quad.next (h : Quad x y a b) (e : Quad y z b c) : ¬Around a b c :=
  (e.2.compose (h.1.compose h.2)).rotate.rotate.reverse

def Band (p q : Fin 3 → Fin n) :=
  ∀ i j, i ≠ j → Quad (p i) (p j) (q i) (q j) ∨ Quad (q i) (q j) (p i) (p j)

lemma Band.opposed (h : Band p q) {i j k : Fin 3} (h₁ : i ≠ j) (h₂ : j ≠ k) (h₃ : k ≠ i)
    (hp : Around (p i) (p j) (p k)) : ¬Around (q i) (q j) (q k) := by
  intro hq
  rcases h _ _ h₁ with a|a <;> rcases h _ _ h₂ with b|b <;> rcases h _ _ h₃ with c|c <;>
    first | exact a.next b hq | exact a.next b hp |
      exact b.next c hq.rotate | exact b.next c hp.rotate |
      exact c.next a hq.rotate.rotate | exact c.next a hp.rotate.rotate

lemma Band.reversal (h : Band p q) (hp : Function.Injective p) (hq : Function.Injective q) :
    Around (p 0) (p 1) (p 2) ↔ ¬Around (q 0) (q 1) (q 2) := by
  constructor
  · exact h.opposed (by decide) (by decide) (by decide)
  intro hn
  have hu := (around_cases (x := q 0) (y := q 1) (z := q 2)
    (hq.ne (by decide)) (hq.ne (by decide)) (hq.ne (by decide))).resolve_left hn
  apply (around_cases (hp.ne (by decide)) (hp.ne (by decide)) (hp.ne (by decide))).resolve_right
  exact fun h₀ => h.opposed (by decide) (by decide) (by decide) h₀ hu

def GridOf (A : Fin n → Finset (Fin r)) (X : Fin 3 → Fin 3 → Fin n) :=
  (∀ i j k l, X i j = X k l → i = k ∧ j = l) ∧
  ∀ i k j l, i ≠ k → j ≠ l → Corner A (X i j) (X i l) (X k j) (X k l)

theorem Masks.no_grid (hm : Masks u v A) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    (X : Fin 3 → Fin 3 → Fin n) : ¬GridOf A X := by
  rintro ⟨hi,hg⟩
  have hf (i) : Function.Injective (X i) := fun _ _ e => (hi _ _ _ _ e).2
  have H (i k : Fin 3) (hik : i ≠ k) :
      Around (X i 0) (X i 1) (X i 2) ↔ ¬Around (X k 0) (X k 1) (X k 2) := by
    have hb : Band (X i) (X k) := by
      intro j l hjl
      exact hm.rectangle hn hv he
        ((hf i).ne hjl) (fun e => hik (hi _ _ _ _ e).1) (fun e => hik (hi _ _ _ _ e).1)
        (fun e => hik (hi _ _ _ _ e).1) (fun e => hik (hi _ _ _ _ e).1)
        ((hf k).ne hjl) (hg _ _ _ _ hik hjl)
    exact hb.reversal (hf i) (hf k)
  have a := H 0 1 (by decide)
  have b := H 1 2 (by decide)
  have c := H 2 0 (by decide)
  tauto

end RankCompetition.NR01.Transfer
