module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Logic.Equiv.Set

@[expose] public section

/-! A nonzero row scaling with nilpotent spectrum has a singular support minor.
The support is a subtype of the actual matrix index type, not a surrogate
matrix. No positivity assumption is needed for the determinant argument. -/
open Matrix Polynomial

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rowSupport (d : ι → ℝ) : Set ι := {i | d i ≠ 0}

def supportBlock (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    Matrix (rowSupport d) (rowSupport d) ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- Principal minor on a subset of the original matrix indices. -/
def principalMinor (A : Matrix ι ι ℝ) (s : Set ι) : ℝ := by
  classical
  exact (A.submatrix (Subtype.val : s → ι) Subtype.val).det

def supportMinor (A : Matrix ι ι ℝ) (d : ι → ℝ) : ℝ :=
  principalMinor A (rowSupport d)

theorem charpoly_diagonal_mul (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (diagonal d * A).charpoly =
      (by
        classical
        exact (diagonal (fun i : rowSupport d => d i) * supportBlock A d).charpoly *
          X ^ Fintype.card ↥(rowSupport d)ᶜ) := by
  classical
  let S := rowSupport d
  let e : S ⊕ ↥Sᶜ ≃ ι := Equiv.Set.sumCompl S
  let B : Matrix S ↥Sᶜ ℝ := fun i j => d i * A i j
  have h : reindex e.symm e.symm (diagonal d * A) =
      fromBlocks (diagonal (fun i : S => d i) * supportBlock A d) B 0
        (0 : Matrix ↥Sᶜ ↥Sᶜ ℝ) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change (diagonal d * A) (i : ι) (j : ι) =
          (diagonal (fun i : S => d i) * supportBlock A d) i j
        simp [Matrix.diagonal_mul, supportBlock]
      | inr j =>
        change (diagonal d * A) (i : ι) (j : ι) = d i * A i j
        simp [Matrix.diagonal_mul]
    | inr i =>
      have hi : d i = 0 := by
        by_contra hn
        exact i.property hn
      cases j with
      | inl j =>
        change (diagonal d * A) (i : ι) (j : ι) = 0
        simp [Matrix.diagonal_mul, hi]
      | inr j =>
        change (diagonal d * A) (i : ι) (j : ι) = 0
        simp [Matrix.diagonal_mul, hi]
  rw [← Matrix.charpoly_reindex e.symm, h, Matrix.charpoly_fromBlocks_zero₂₁,
    Matrix.charpoly_zero]

theorem support_minor_eq_zero_of_charpoly (A : Matrix ι ι ℝ) (d : ι → ℝ)
    (hd : ∃ i, d i ≠ 0) (hn : (diagonal d * A).charpoly = X ^ Fintype.card ι) :
    supportMinor A d = 0 := by
  classical
  let S := rowSupport d
  let e : S ⊕ ↥Sᶜ ≃ ι := Equiv.Set.sumCompl S
  have hc : Fintype.card ι = Fintype.card S + Fintype.card ↥Sᶜ := by
    rw [← Fintype.card_congr e, Fintype.card_sum]
  have hp : (diagonal (fun i : S => d i) * supportBlock A d).charpoly *
      X ^ Fintype.card ↥Sᶜ = X ^ Fintype.card S * X ^ Fintype.card ↥Sᶜ := by
    rw [← pow_add, ← hc, ← hn]
    exact (charpoly_diagonal_mul A d).symm
  have hq : (diagonal (fun i : S => d i) * supportBlock A d).charpoly =
      X ^ Fintype.card S :=
    mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hp
  haveI : Nonempty S := ⟨⟨hd.choose, hd.choose_spec⟩⟩
  have hv := congrArg (Polynomial.eval (0 : ℝ)) hq
  rw [Matrix.eval_charpoly, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow Fintype.card_ne_zero, map_zero, zero_sub,
    Matrix.det_neg, Matrix.det_mul, Matrix.det_diagonal] at hv
  have hprod : (∏ i : S, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => i.property)
  change principalMinor A S = 0
  exact (mul_eq_zero.mp (mul_eq_zero.mp hv |>.resolve_left
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))).resolve_left hprod

/-- The support term of the characteristic polynomial, with the conventional
(-1)^|S| sign for det(XI - M). -/
theorem coeff_diagonal_mul_complement (A : Matrix ι ι ℝ) (d : ι → ℝ) :
    (by
      classical
      exact ((diagonal d * A).charpoly).coeff (Fintype.card ↥(rowSupport d)ᶜ) =
        (-1 : ℝ) ^ Fintype.card (rowSupport d) *
          ((∏ i : rowSupport d, d i) * supportMinor A d)) := by
  classical
  rw [charpoly_diagonal_mul A d]
  rw [Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly, map_zero, zero_sub,
    Matrix.det_neg, Matrix.det_mul, Matrix.det_diagonal]
  rfl

/-- Nonvanishing proper minors alone force full support, as needed for L. -/
theorem positive_of_proper_minors (A : Matrix ι ι ℝ) (d : ι → ℝ)
    (hd₀ : ∀ i, 0 ≤ d i) (hd : ∃ i, d i ≠ 0)
    (hm : ∀ s : Set ι, s.Nonempty → s ≠ Set.univ → principalMinor A s ≠ 0)
    (hn : (diagonal d * A).charpoly = X ^ Fintype.card ι) :
    ∀ i, 0 < d i := by
  have hS : rowSupport d = Set.univ := by
    by_contra h
    exact hm _ ⟨hd.choose, hd.choose_spec⟩ h
      (support_minor_eq_zero_of_charpoly A d hd hn)
  intro i
  have hi : i ∈ rowSupport d := by rw [hS]; trivial
  exact lt_of_le_of_ne (hd₀ i) (Ne.symm hi)

/-- A form of the obstruction used for normalized limit matrices. -/
theorem not_zero_spectrum_of_nonnegative (A : Matrix ι ι ℝ) (d : ι → ℝ)
    (_hd₀ : ∀ i, 0 ≤ d i) (hd : ∃ i, d i ≠ 0)
    (hm : ∀ s : Set ι, s.Nonempty → principalMinor A s ≠ 0) :
    (diagonal d * A).charpoly ≠ X ^ Fintype.card ι := by
  classical
  intro hn
  apply hm (rowSupport d) ⟨hd.choose, hd.choose_spec⟩
  exact support_minor_eq_zero_of_charpoly A d hd hn

/-- Genuine matrix nilpotence implies the same support minor vanishes. -/
theorem support_minor_eq_zero_of_nilpotent (A : Matrix ι ι ℝ) (d : ι → ℝ)
    (hd : ∃ i, d i ≠ 0) (hn : IsNilpotent (diagonal d * A)) :
    supportMinor A d = 0 := by
  apply support_minor_eq_zero_of_charpoly A d hd
  exact sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hn).eq_zero

#print axioms IE28.charpoly_diagonal_mul
#print axioms IE28.coeff_diagonal_mul_complement
#print axioms IE28.positive_of_proper_minors
#print axioms IE28.support_minor_eq_zero_of_nilpotent
#print axioms IE28.support_minor_eq_zero_of_charpoly
#print axioms IE28.not_zero_spectrum_of_nonnegative

end
end IE28
