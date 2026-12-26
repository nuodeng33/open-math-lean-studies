module

public import RankCompetition.NR01.TransferWedgeOrder

/-! A finite noncrossing family of intervals of odd length.
Delete a shortest interval and contract two of its interior
positions. All remaining endpoint comparisons are preserved. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Diagonals

variable {V : Type*} {S : Finset V} {l r : V → ℕ} {L : ℕ}

structure Family (S : Finset V) (l r : V → ℕ) (L : ℕ) : Prop where
  size : ∀ x ∈ S, l x+3 ≤ r x
  parity : ∀ x ∈ S, (r x - l x)%2 = 1
  within : ∀ x ∈ S, r x ≤ L
  unique : ∀ x ∈ S, ∀ y ∈ S, l x = l y → r x = r y → x = y
  ordered : ∀ x ∈ S, ∀ y ∈ S, l x < l y → l y < r x → r y ≤ r x

def cut (a t : ℕ) := if t ≤ a then t else t-2

def away (a t : ℕ) := t ≤ a ∨ a+3 ≤ t

lemma cut_strict {a x y : ℕ} (hx : away a x) (hy : away a y) :
    cut a x < cut a y ↔ x < y := by
  unfold cut away at *
  split <;> split <;> omega

lemma cut_le {a x y : ℕ} (hx : away a x) (hy : away a y) :
    cut a x ≤ cut a y ↔ x ≤ y := by
  rw [← not_lt,cut_strict hy hx,not_lt]

lemma cut_eq {a x y : ℕ} (hx : away a x) (hy : away a y) :
    cut a x = cut a y ↔ x = y := by
  rw [le_antisymm_iff,cut_le hx hy,cut_le hy hx,le_antisymm_iff]

lemma Family.endpoints (h : Family S l r L) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hn : y ≠ x)
    (hm : r x - l x ≤ r y - l y) :
    (r y ≤ l x) ∨ (r x ≤ l y) ∨ (l y ≤ l x ∧ r x ≤ r y ∧ l x ≠ l y ∨
      l y = l x ∧ r x < r y) := by
  have hs := h.size x hx
  have ht := h.size y hy
  have hu : l x ≠ l y ∨ r x ≠ r y := by
    by_contra! he
    exact hn (h.unique x hx y hy he.1 he.2).symm
  have hh := h.ordered x hx y hy
  have hk := h.ordered y hy x hx
  omega

lemma Family.far (h : Family S l r L) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hn : y ≠ x)
    (hm : r x - l x ≤ r y - l y) :
    away (l x) (l y) ∧ away (l x) (r y) := by
  have he := h.endpoints hx hy hn hm
  have hs := h.size x hx
  have ht := h.size y hy
  unfold away
  omega

lemma Family.lengths (h : Family S l r L) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hn : y ≠ x)
    (hm : r x - l x ≤ r y - l y) :
    cut (l x) (l y)+3 ≤ cut (l x) (r y) ∧
    (cut (l x) (r y) - cut (l x) (l y)) % 2 = 1 := by
  have he := h.endpoints hx hy hn hm
  have hs := h.size x hx
  have ht := h.size y hy
  have hp := h.parity y hy
  unfold cut
  split <;> split <;> omega

end RankCompetition.NR01.Transfer.Diagonals
