import KSFinalGfShared

namespace KSFinal
namespace GraphFour

open Finset CarrierUnion

namespace Counts

/-- At a four-leaf star the leaf slots are forced, and the center
has degree four for the input, degree two for the desired tensor. -/
theorem star_step (i : ℕ) : 2*mult 2 i ≤ mult 4 i := by
  have a := criterion 2 i
  by_cases e : i = 0 ∨ i = 2
  · rcases e with rfl|rfl <;> decide
  have z : mult 2 i = 0 := by omega
  rw [z,mul_zero]
  exact Nat.zero_le _

def star (s n k : ℕ) :=
  ∀ m : Fin s → ℕ,
    Shared (n * copies (fun _ => 4) m) (k * copies (fun _ => 2) m)

theorem tower (s n k : ℕ) : star s n k ↔ k ≤ n*2^s := by
  constructor
  · intro h
    have q := (shared_iff _ _).mp (h (fun _ => 0))
    simpa [copies,show mult 2 0 = 1 from rfl,fourth.1] using q
  intro h m
  rw [shared_iff]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have e := prod_le_prod (s := (univ : Finset (Fin s)))
    (f := fun i => 2*mult 2 (m i)) (g := fun i => mult 4 (m i))
    (fun i _ => star_step (m i))
  simpa [copies,prod_mul_distrib] using e

theorem top (s n k : ℕ) :
    Shared (n * copies (fun _ : Fin s => 4) (fun _ => 2)) k ↔ k ≤ n*3^s := by
  simp [shared_iff,copies,fourth.2.1]

theorem first_gap :
    Shared (24 * copies (fun _ : Fin 1 => 4) (fun _ => 2)) 72 ∧
    star 1 24 48 ∧ ¬star 1 24 49 ∧
    star 1 (24*5*(6+34*4)) 34080 ∧ ¬star 1 (24*5*(6+34*4)) 34081 := by
  rw [top,tower,tower,tower,tower]
  decide

end Counts

end GraphFour
end KSFinal
