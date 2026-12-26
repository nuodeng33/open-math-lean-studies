module

public import RankCompetition.NR01.TransferArcGraph

/-! If noncrossing arrows contained in an interval cover
every cut, they give a directed path between its endpoints. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc

inductive Increasing (E : ℕ → ℕ → Prop) : ℕ → ℕ → Prop
  | refl (x : ℕ) : Increasing E x x
  | step {x y z : ℕ} (h : E x y) (g : Increasing E y z) : Increasing E x z

def Cuts (E : ℕ → ℕ → Prop) (x y : ℕ) :=
  ∀ z, x ≤ z → z < y → ∃ a b, E a b ∧ x ≤ a ∧ a ≤ z ∧ z < b ∧ b ≤ y

structure Diagram (E : ℕ → ℕ → Prop) : Prop where
  incr : ∀ x y, E x y → x < y
  parity : ∀ x y, E x y → x%2 ≠ y%2
  nest : ∀ x y a b, E x y → E a b → x < a → a < y → b ≤ y

variable {E : ℕ → ℕ → Prop} {x y z a b : ℕ}

lemma Increasing.snoc (h : Increasing E x y) (g : E y z) : Increasing E x z := by
  induction h with
  | refl _ => exact step g (refl _)
  | step h _ ih => exact step h (ih g)

lemma Increasing.bound (h : Increasing E x y) (d : Diagram E) : x ≤ y := by
  induction h with
  | refl _ => exact le_rfl
  | step h _ ih => exact (d.incr _ _ h).le.trans ih

lemma Increasing.prefix (h : Increasing E x y) (d : Diagram E)
    (he : E a b) (hl : x ≤ a) (hr : a ≤ y) (ht : y < b) : Increasing E x a := by
  induction h with
  | refl _ =>
    obtain rfl := le_antisymm hl hr
    exact refl _
  | @step x z y h g ih =>
    rcases hl.eq_or_lt with e|e
    · subst a
      exact refl _
    have hz : z ≤ a := by
      by_contra! h'
      exact ht.not_ge ((d.nest _ _ _ _ h he e h').trans (g.bound d))
    exact step h (ih hz hr ht)

lemma Cuts.increasing (h : Cuts E x y) (d : Diagram E) (hl : x ≤ y) : Increasing E x y := by
  suffices hh : ∀ k z : ℕ, y-z = k → z ≤ y → Increasing E x z → Increasing E x y from
    hh _ _ rfl hl (.refl _)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z hk hz h'
    rcases hz.eq_or_lt with e|e
    · exact e ▸ h'
    obtain ⟨a,b,he,ha,ha',hb,hb'⟩ := h z (h'.bound d) e
    exact ih (y-b) (by omega) b rfl hb' ((h'.prefix d he ha ha' hb).snoc he)

lemma Increasing.odd (h : Increasing E x y) (d : Diagram E)
    (hp : x%2 ≠ y%2) : OddWalk E x y := by
  suffices hh : ∀ k x : ℕ, y-x = k → Increasing E x y → x%2 ≠ y%2 → OddWalk E x y from
    hh _ _ rfl h hp
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z hk h' he
    cases h' with
    | refl => contradiction
    | @step _ a _ ha h₁ =>
      cases h₁ with
      | refl => exact .one ha
      | @step _ b _ hb h₂ =>
        have h₃ := d.incr _ _ ha
        have h₄ := d.incr _ _ hb
        have h₅ := d.parity _ _ ha
        have h₆ := d.parity _ _ hb
        have h₇ := h₂.bound d
        exact .step ha hb (ih (y-b) (by omega) b rfl h₂ (by omega))

end RankCompetition.NR01.Transfer.Arc
