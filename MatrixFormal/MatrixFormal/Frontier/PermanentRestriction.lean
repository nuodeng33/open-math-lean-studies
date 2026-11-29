import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Exact restriction identity for the zero-permanent problem (RA-16).
Let one designated entry in each of a selection of columns be a free sign.
The Walsh coefficient for their full product recovers the permanent after
the selected columns are replaced by coordinate vectors. All other entries
are fixed arbitrary integers. The statement concerns restrictions, not the
zero probability on the whole cube. -/
namespace PermanentRestriction

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sign (b : Bool) : ℤ := if b then 1 else -1

def charFactor (S : Finset ι) (j : ι) (b : Bool) : ℤ :=
  if j ∈ S then sign b else 1

def entry (A : Matrix ι ι ℤ) (S : Finset ι) (r : ι → ι)
    (i j : ι) (b : Bool) : ℤ :=
  if j ∈ S ∧ i = r j then sign b else A i j

def varied (A : Matrix ι ι ℤ) (S : Finset ι) (r : ι → ι)
    (b : ι → Bool) : Matrix ι ι ℤ := fun i j => entry A S r i j (b j)

def pinned (A : Matrix ι ι ℤ) (S : Finset ι) (r : ι → ι) :
    Matrix ι ι ℤ := fun i j => if j ∈ S then (if i = r j then 1 else 0) else A i j

omit [Fintype ι] in
private theorem one_column (A : Matrix ι ι ℤ) (S : Finset ι) (r : ι → ι) (i j : ι) :
    (∑ b : Bool, charFactor S j b * entry A S r i j b) = 2 * pinned A S r i j := by
  rw [Fintype.sum_bool]
  by_cases h : j ∈ S <;> by_cases e : i = r j <;>
    simp [charFactor, entry, pinned, h, e, sign] <;> ring

/-- Unnormalized Fourier coefficient on the sign cube; coordinates outside S
are summed too, accounting for the power of two in all dimensions. -/
theorem extract (A : Matrix ι ι ℤ) (S : Finset ι) (r : ι → ι) :
    (∑ b : ι → Bool, (∏ j, charFactor S j (b j)) * (varied A S r b).permanent) =
      2^(Fintype.card ι) * (pinned A S r).permanent := by
  classical
  simp only [Matrix.permanent, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [varied, ← Finset.prod_mul_distrib]
  have split := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    (fun j b => charFactor S j b * entry A S r (σ j) j b)
  simp only [Fintype.piFinset_univ] at split
  rw [← split]
  simp only [one_column, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem exists_nonzero_of_pinned (A : Matrix ι ι ℤ) (S : Finset ι) (r : ι → ι)
    (h : (pinned A S r).permanent ≠ 0) :
    ∃ b : ι → Bool, (varied A S r b).permanent ≠ 0 := by
  by_contra! hn
  have he := extract A S r
  simp only [hn, mul_zero, Finset.sum_const_zero] at he
  exact (mul_ne_zero (pow_ne_zero _ (by decide : (2:ℤ) ≠ 0)) h) he.symm

/-- A restriction that leaves a full transversal free cannot force the
permanent to vanish for all sign assignments. -/
theorem free_transversal (A : Matrix ι ι ℤ) (σ : Equiv.Perm ι) :
    ∃ b : ι → Bool, (varied A Finset.univ σ b).permanent ≠ 0 := by
  apply exists_nonzero_of_pinned
  have hp : pinned A Finset.univ σ = (1 : Matrix ι ι ℤ).submatrix id σ := by
    ext i j
    simp [pinned, Matrix.one_apply]
  rw [hp, Matrix.permanent_permute_rows, Matrix.permanent_one]
  decide

end PermanentRestriction
