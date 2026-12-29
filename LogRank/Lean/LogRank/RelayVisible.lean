module

public import LogRank.RelaySizes

/-! One-color observations on the selected shifts give a common budget for the endpoint table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Spread
variable [Fintype A] [Fintype B] {M : A → Word B → Bool}
  {S : Finset (Word B)}

theorem endpoint (hr : (commMatrix M).rank ≤ 2^n)
    (hs : Fintype.card (Word B) ≤ 2^n*S.card)
    (hc : ∀ i ∈ S, Periods.Seen (Periods.diff M i) n) :
    Computes M (Periods.total n) := by
  have he : S ⊆ Periods.visible M n :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,hc i hi⟩
  have hp := Periods.visible_protocol (g := M) (b := n) (c := n) (r := 2^n)
    (hs.trans (Nat.mul_le_mul_left _ (card_le_card he))) hr
  rw [height,Nat.log_pow (by decide)] at hp
  exact hp

theorem cost_visible (hc : ∀ i ∈ S, Periods.price M i ≤ c) (hs : c ≤ n) :
    ∀ i ∈ S, Periods.Seen (Periods.diff M i) n := by
  intro i hi
  apply (Periods.seen_iff _ _).mpr
  exact ⟨false,((computes_min _).weaken ((hc i hi).trans hs)).covers _⟩

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}
  {l : Source n Y → A} {e : Target n X → Word B}

theorem binary_copies [Nonempty X] [Nonempty Y]
    (he : ∀ x y, M (l x) (e y) = test f n x y) (hr : (commMatrix M).rank ≤ 2^n)
    (hs : Fintype.card (Word B) ≤ 2^n*S.card)
    (hc : ∀ i ∈ S, Periods.Seen (Periods.diff M i) n) :
    ∃ i ∈ S, Copies f (Periods.diff M i) := by
  have hx := endpoint hr hs hc
  obtain ⟨D⟩ := tiles hx.covers
  have h : Realizes f M l e := he
  obtain ⟨E,hE,hg⟩ := copies Switchboard.translations h (parameters n).1
    (parameters n).2 D id id
  obtain ⟨i,hi,hu⟩ := outside_bad hs (Nat.lt_succ_self n) hE
  exact ⟨i,hi,hg i hu⟩

end LogRank.Relay
