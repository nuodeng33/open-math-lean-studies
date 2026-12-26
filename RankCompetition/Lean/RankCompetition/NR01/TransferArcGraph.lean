module

public import RankCompetition.NR01.TransferArcWalk

/-! A shortest chord containing an active point in a diagram
with no leaves would have a path through its interior points.
Noncrossing forces every intermediate point to have a neighbor
on each side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace RankCompetition.NR01.Transfer.Arc

def Adjacent (E : ℕ → ℕ → Prop) (x y : ℕ) := E x y ∨ E y x

def Active (E : ℕ → ℕ → Prop) (x : ℕ) := ∃ y, Adjacent E x y

def Inside (E : ℕ → ℕ → Prop) (x y : ℕ) := ∃ z, Active E z ∧ x < z ∧ z < y

structure Ordered (E : ℕ → ℕ → Prop) : Prop where
  incr : ∀ x y, E x y → x < y
  parity : ∀ x y, E x y → x%2 ≠ y%2
  nest : ∀ x y a b, E x y → E a b → x < a → a < y → b ≤ y
  two : ∀ x, Active E x → ∃ a b, Adjacent E x a ∧ Adjacent E x b ∧ a ≠ b

structure Shortest (E : ℕ → ℕ → Prop) (x y : ℕ) : Prop where
  edge : E x y
  middle : Inside E x y
  best : ∀ a b, E a b → Inside E a b → y-x ≤ b-a

variable {E : ℕ → ℕ → Prop} {x y z t : ℕ}

lemma Adjacent.turn (h : Adjacent E x y) : Adjacent E y x := Or.symm h

lemma Ordered.no_loop (h : Ordered E) (he : Adjacent E x y) : x ≠ y := by
  rintro rfl
  exact lt_irrefl _ (h.incr _ _ (he.elim id id))

lemma Ordered.left (h : Ordered E) (he : Adjacent E x y) (hl : x < y) : E x y :=
  he.resolve_right (fun e => hl.not_ge (h.incr _ _ e).le)

lemma Shortest.within (s : Shortest E x y) (h : Ordered E)
    (hz : x < z) (hz' : z < y) (ht : Adjacent E z t) : x ≤ t ∧ t ≤ y := by
  rcases ht with he|he
  · exact ⟨(hz.trans (h.incr _ _ he)).le,h.nest _ _ _ _ s.edge he hz hz'⟩
  have hh := h.incr _ _ he
  exact ⟨le_of_not_gt fun e => hz'.not_ge (h.nest _ _ _ _ he s.edge e hz),
    (hh.trans hz').le⟩

lemma Shortest.neighbors (s : Shortest E x y) (h : Ordered E)
    (hz : Active E z) (hl : x < z) (hr : z < y) :
    (∃ a, x ≤ a ∧ E a z) ∧ (∃ b, E z b ∧ b ≤ y) := by
  obtain ⟨p,q,hp,hq,hne⟩ := h.two _ hz
  have h₁ := s.within h hl hr hp
  have h₂ := s.within h hl hr hq
  have split (a b : ℕ) (ha : Adjacent E z a) (hb : Adjacent E z b)
      (hs : a < b) : a < z ∧ z < b := by
    have hh := s.within h hl hr ha
    have hk := s.within h hl hr hb
    have hu := h.no_loop ha
    have hv := h.no_loop hb
    constructor
    · by_contra! e
      have hz' : z < a := e.lt_of_ne hu
      have := s.best _ _ (h.left hb (hz'.trans hs)) ⟨a,⟨z,ha.turn⟩,hz',hs⟩
      omega
    by_contra! e
    have hz' : b < z := e.lt_of_ne (Ne.symm hv)
    have := s.best _ _ (h.left ha.turn (hs.trans hz')) ⟨b,⟨z,hb.turn⟩,hs,hz'⟩
    omega
  rcases lt_or_gt_of_ne hne with h'|h'
  · obtain ⟨ha,hb⟩ := split p q hp hq h'
    exact ⟨⟨_,h₁.1,h.left hp.turn ha⟩,⟨_,h.left hq hb,h₂.2⟩⟩
  obtain ⟨ha,hb⟩ := split q p hq hp h'
  exact ⟨⟨_,h₂.1,h.left hq.turn ha⟩,⟨_,h.left hp hb,h₁.2⟩⟩

end RankCompetition.NR01.Transfer.Arc
