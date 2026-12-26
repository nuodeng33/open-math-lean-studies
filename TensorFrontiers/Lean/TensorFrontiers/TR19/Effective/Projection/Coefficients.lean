module

public import TensorFrontiers.TR19.Effective.Cost

/-! Bounds on coefficient expressions under differentiation, truncation and pseudo-division. -/

@[expose] public section
set_option autoImplicit false

open TensorFrontiers.Exact StructureCompetition.RealProjection Polynomial
open scoped Polynomial

namespace TensorFrontiers.TR19.Effective.Projection

variable {ι : Type} {b : ℕ} {p q : (ZPoly ι)[X]}

theorem zero_row : Lifted b (0 : (ZPoly ι)[X]) := by
  refine ⟨by simp, fun i => ?_⟩
  rw [coeff_zero]
  exact Cost.zero

/-- Removing the leading term merely replaces its coefficient by zero. -/
theorem shorten_row (hp : Lifted b p) : Lifted b (shorten p) := by
  unfold shorten
  constructor
  · apply (natDegree_sub_le _ _).trans
    exact max_le hp.1 ((natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans hp.1))
  intro i
  rw [coeff_sub,coeff_C_mul_X_pow]
  split
  · rename_i hi
    rw [hi,coeff_natDegree,sub_self]
    exact Cost.zero
  rw [sub_zero]
  exact hp.2 i

theorem cut_row (hp : Lifted b p) (hq : q ∈ cuts p) : Lifted b q := by
  let _ : DecidableEq (ZPoly ι) := Classical.typeDecidableEq _
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
  clear hi hq
  induction i with
  | zero => exact hp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact shorten_row ih

theorem derivative_row (hp : Lifted b p) : Lifted (b + 1) (derivative p) := by
  constructor
  · exact (natDegree_derivative_le p).trans ((Nat.sub_le _ _).trans (Nat.le_succ_of_le hp.1))
  intro i
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ b
  · apply (hp.2 (i + 1)).mul
    simpa only [Nat.cast_add,Nat.cast_one] using (Cost.nat (ι := ι) (i + 1) hi)
  rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (lt_of_not_ge hi)),zero_mul]
  exact Cost.zero

theorem jet_row (hp : Lifted b p) (hq : q ∈ jets p) : Lifted (b + b) q := by
  let _ : DecidableEq (ZPoly ι) := Classical.typeDecidableEq _
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
  have aux (n : ℕ) : Lifted (b + n) (derivative^[n] p) := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact derivative_row ih
  exact (aux i).mono (Nat.add_le_add_left ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hp.1) b)

/-- A cancellation has two coefficient products followed by one subtraction. -/
theorem cancel_row (hp : Lifted b p) (hq : Lifted b q) (hpos : 0 < q.natDegree)
    (hd : q.natDegree ≤ p.natDegree) : Lifted (b + 2) (cancelTop p q) := by
  have hc : Cost b p.leadingCoeff := hp.2 p.natDegree
  have hd' : Cost b q.leadingCoeff := hq.2 q.natDegree
  constructor
  · exact (cancelTop_lt hd (hpos.trans_le hd)).le.trans (hp.1.trans (Nat.le_add_right ..))
  intro i
  rw [cancelTop, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow']
  refine (hd'.mul (hp.2 i)).sub (hc.mul ?_)
  split
  · exact hq.2 _
  exact Cost.zero

theorem prem_row (hp : Lifted b p) (hq : Lifted b q) (hpos : 0 < q.natDegree) (k : ℕ) :
    Lifted (b + 2 * k) (prem q k p) := by
  induction k generalizing p b with
  | zero => simpa only [prem, Nat.mul_zero, Nat.add_zero] using hp
  | succ k ih =>
    rw [prem]
    split
    · exact hp.mono (Nat.le_add_right ..)
    rename_i h
    have hstep := cancel_row hp hq hpos (le_of_not_gt h)
    exact (ih hstep (hq.mono (Nat.le_add_right ..))).mono (by omega)

theorem residue_row (hp : Lifted b p) (hq : Lifted b q) :
    Lifted (b + 2 * b) (residue p q) := by
  unfold residue
  split
  · rename_i hpos
    exact (prem_row hp hq hpos p.natDegree).mono
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp.1) _)
  exact zero_row

end TensorFrontiers.TR19.Effective.Projection
