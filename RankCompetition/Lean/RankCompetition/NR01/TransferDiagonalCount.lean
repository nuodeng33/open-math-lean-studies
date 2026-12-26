module

public import RankCompetition.NR01.TransferDiagonalTrim

/-! Counting odd diagonals via successive contractions.
The outer side can be included as one more interval. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Diagonals

variable {V : Type*} {S : Finset V} {l r : V → ℕ} {L : ℕ}

lemma Family.compress (h : Family S l r L) {x : V} (hx : x ∈ S)
    (hm : ∀ y ∈ S, r x - l x ≤ r y - l y) :
    Family (S.erase x) (cut (l x) ∘ l) (cut (l x) ∘ r) (L-2) := by
  have hf (y) (hy : y ∈ S.erase x) :=
    h.far hx (mem_erase.mp hy).2 (mem_erase.mp hy).1 (hm y (mem_erase.mp hy).2)
  have ht (y) (hy : y ∈ S.erase x) :=
    h.lengths hx (mem_erase.mp hy).2 (mem_erase.mp hy).1 (hm y (mem_erase.mp hy).2)
  refine ⟨fun y hy => (ht y hy).1,fun y hy => (ht y hy).2,?_,?_,?_⟩
  · intro y hy
    have hl : l x + 3 ≤ L := (h.size x hx).trans (h.within x hx)
    have hp := h.within y (mem_erase.mp hy).2
    change cut _ _ ≤ _
    unfold cut
    split <;> omega
  · intro y hy z hz h₁ h₂
    exact h.unique y (mem_erase.mp hy).2 z (mem_erase.mp hz).2
      ((cut_eq (hf y hy).1 (hf z hz).1).mp h₁) ((cut_eq (hf y hy).2 (hf z hz).2).mp h₂)
  intro y hy z hz h₁ h₂
  apply (cut_le (hf z hz).2 (hf y hy).2).mpr
  exact h.ordered y (mem_erase.mp hy).2 z (mem_erase.mp hz).2
    ((cut_strict (hf y hy).1 (hf z hz).1).mp h₁)
    ((cut_strict (hf z hz).1 (hf y hy).2).mp h₂)

theorem Family.count (h : Family S l r L) (hl : 1 ≤ L) : 2*S.card+1 ≤ L := by
  induction S using Finset.strongInductionOn generalizing l r L with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|he
    · simpa using hl
    obtain ⟨x,hx,hm⟩ := S.exists_min_image (fun x => r x - l x) he
    have hp := (h.size x hx).trans (h.within x hx)
    have ht := ih _ (erase_ssubset hx) (h.compress hx hm) (by omega)
    rw [card_erase_of_mem hx] at ht
    omega

def intervals (S : Finset V) (l r : V → ℕ) := S.image fun x => (l x,r x)

lemma Family.intervals (h : Family S l r L) :
    Family (Diagonals.intervals S l r) Prod.fst Prod.snd L := by
  constructor
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact h.size x hx
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact h.parity x hx
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact h.within x hx
  · exact fun _ _ _ _ => Prod.ext
  intro p hp q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
  exact h.ordered x hx y hy

theorem Family.internal (h : Family S l r L)
    (hl : 3 ≤ L) (ho : L%2 = 1) (hi : ∀ x ∈ S, l x ≠ 0 ∨ r x ≠ L) :
    2*S.card+3 ≤ L := by
  let T := Diagonals.intervals S l r
  have ht : Family T Prod.fst Prod.snd L := h.intervals
  have hi' : (0,L) ∉ T := by
    intro he
    obtain ⟨x,hx,hh⟩ := mem_image.mp he
    exact (hi x hx).elim (fun h => h (congrArg Prod.fst hh)) (fun h => h (congrArg Prod.snd hh))
  have hc : T.card = S.card := by
    apply card_image_of_injOn
    exact fun x hx y hy e => h.unique x hx y hy (congrArg Prod.fst e) (congrArg Prod.snd e)
  have hh : Family (insert (0,L) T) Prod.fst Prod.snd L := by
    constructor
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact hl
      exact ht.size p hp
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact ho
      exact ht.parity p hp
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact le_rfl
      exact ht.within p hp
    · exact fun _ _ _ _ => Prod.ext
    intro p hp q hq he hf
    rcases mem_insert.mp hq with rfl|hq
    · exact (Nat.not_lt_zero _ he).elim
    rcases mem_insert.mp hp with rfl|hp
    · exact ht.within q hq
    exact ht.ordered p hp q hq he hf
  have ht' := hh.count (by omega)
  rw [card_insert_of_notMem hi',hc] at ht'
  omega

end RankCompetition.NR01.Transfer.Diagonals
