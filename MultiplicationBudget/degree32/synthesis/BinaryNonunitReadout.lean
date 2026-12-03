import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace MF25.BinaryNonunitReadout

/-- A nonzero root of the divisibility obstruction cannot live in any
binary residue field of odd extension degree. -/
theorem final_residue {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {f : ℕ} (hc : Fintype.card K = 2^f) (hf : Odd f)
    (a : K) (ha : a ≠ 0) : a^2*(a^2+a+1) ≠ 0 := by
  intro eq
  have root := (mul_eq_zero.mp eq).resolve_left (pow_ne_zero 2 ha)
  have two : (2:K)=0 := CharP.cast_eq_zero K 2
  have four : a^4=a := by linear_combination (a^2-a)*root
  have ev (n : ℕ) : a^(2^(2*n))=a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih]
      simpa using four
  obtain ⟨k, rfl⟩ := hf
  have sq : a^2=a := by
    have h := FiniteField.pow_card a
    rwa [hc, pow_succ, pow_mul, ev] at h
  have contra : (1:K)=0 := by linear_combination root-sq-a*two
  exact one_ne_zero contra

/-- Strict gain for a square at the odd valuation of 2. -/
theorem square_gains {e m : ℤ} (he : Odd e) (hm : e ≤ 2*m) : e < 2*m := by
  obtain ⟨k,h⟩ := he
  omega

end MF25.BinaryNonunitReadout
#print axioms MF25.BinaryNonunitReadout.final_residue
#print axioms MF25.BinaryNonunitReadout.square_gains
