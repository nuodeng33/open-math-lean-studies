import RotorTrace
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

noncomputable section
namespace Rotor
open Matrix

variable {R I D : Type*} [Field R] [StarRing R] [LinearOrder I] [Fintype D] [DecidableEq D]
 [CharZero R]

abbrev OddRow (I : Type*) := { s : Finset I // Odd s.card }

namespace OddRow
omit [LinearOrder I] in
theorem live (s : OddRow I) : s.val.Nonempty := by
  apply Finset.card_pos.mp
  have h := Nat.odd_iff.mp s.prop
  omega

def pivot (s : OddRow I) := s.val.min' (live s)

theorem inside (s : OddRow I) : pivot s ∈ s.val := Finset.min'_mem s.val (live s)

theorem smaller {s : OddRow I} {i : I} (h : i ∈ s.val) :
    Even (s.val.erase i).card := by
  rw [Finset.card_erase_of_mem h, Nat.even_iff]
  have q := Nat.odd_iff.mp s.prop
  omega

theorem diff {s t : OddRow I} {i : I} (u : i ∈ s.val) (v : i ∈ t.val) (h : s ≠ t) :
    s.val.erase i ≠ t.val.erase i := by
  intro q
  apply h
  apply Subtype.ext
  rw [← Finset.insert_erase u, q, Finset.insert_erase v]

end OddRow
open OddRow

namespace Block
variable [Fintype I] (b : Block I D R)
variable (a : OddRow I → I → R)

def read (X : I → Matrix D D R) (s : OddRow I) : R :=
  ∑ i ∈ s.val, a s i * trace (X i * b.word (s.val.erase i))

def drive (y : OddRow I → R) (i : I) : Matrix D D R :=
  ∑ t : OddRow I, if pivot t = i then
    (y t / (Fintype.card D * a t i)) • (b.word (t.val.erase i))ᴴ else 0

theorem oneRow (y : OddRow I → R) (s : OddRow I) (i : I) (p : i ∈ s.val) :
    trace (b.drive a y i * b.word (s.val.erase i)) =
      if pivot s = i then y s / (Fintype.card D * a s i) * Fintype.card D else 0 := by
  unfold drive
  rw [Finset.sum_mul, trace_sum, Finset.sum_eq_single s]
  · split
    · rw [Matrix.smul_mul, trace_smul, b.gram _ _ (smaller p) (smaller p),
        ite_eq_left rfl, smul_eq_mul]
    · simp
  · intro t _ h
    by_cases k : pivot t = i
    · have q : i ∈ t.val := k ▸ inside t
      rw [ite_eq_left k, Matrix.smul_mul, trace_smul, b.gram _ _ (smaller q) (smaller p),
        ite_eq_right (diff q p h), smul_zero]
    · simp [k]
  · simp

variable [Nonempty D]

theorem right (nz : ∀ s i, i ∈ s.val → a s i ≠ 0) (y : OddRow I → R) :
    b.read a (b.drive a y) = y := by
  funext s
  unfold read
  rw [Finset.sum_eq_single (pivot s)]
  · rw [b.oneRow a _ _ _ (inside s), ite_eq_left rfl,
      mul_comm (a s _), mul_assoc, div_mul_cancel₀]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (nz _ _ (inside s))
  · intro i h e
    rw [b.oneRow a _ _ _ h, ite_eq_right (Ne.symm e), mul_zero]
  · exact fun e => (e (inside s)).elim

end Block
end Rotor