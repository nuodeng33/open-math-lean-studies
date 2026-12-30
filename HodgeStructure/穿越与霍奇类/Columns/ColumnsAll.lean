import ColumnsCount

namespace Columns

variable {m q j i b : ℕ} {u : List ℕ}

variable {R : Type*}
open Finset

variable {s : Finset R} {Cs : List (Col R)}

theorem bound (g : valid s.card (Cs.map Col.n)) :
    (s.card.factorial:ℤ) *
        (chart (fun q => (q:ℤ)-s.card) (Cs.map Col.n)).coeff s.card ≤ tally Cs s := by
  rw [←sheet,tally_count]
  exact le_trans (lower g le_rfl) (pessimistic g le_rfl)

theorem bound_inj (g : valid s.card (Cs.map Col.n))
    (h : ∀ c ∈ Cs, Function.Injective c.put) :
    tally Cs s ≤ (s.card.factorial:ℤ) *
        (chart Nat.cast (Cs.map Col.n)).coeff s.card := by
  rw [←sheet,tally_count,←ideal h]
  exact upper g le_rfl

theorem best {As : List (Col R)} (g : valid s.card (Cs.map Col.n))
    (w : As.map Col.n = Cs.map Col.n)
    (h : ∀ c ∈ As, Function.Injective c.put) :
    let m := s.card
    let u := Cs.map Col.n
    (m.factorial:ℤ) * (chart (fun q => (q:ℤ)-m) u).coeff m ≤ tally As s ∧
    tally As s ≤ (m.factorial:ℤ) * (chart Nat.cast u).coeff m ∧
    tally As s ≤ tally Cs s := by
  dsimp only
  have z : valid s.card (As.map Col.n) := by rwa [w]
  refine ⟨?_,?_,?_⟩
  · rw [← w]
    exact bound z
  · rw [← w]
    exact bound_inj z h
  · rw [tally_count,tally_count]
    exact compare g w h

end Columns
