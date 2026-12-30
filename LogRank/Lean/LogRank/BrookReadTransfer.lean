module

public import LogRank.BrookReadBase

/-! Iterating a head bound controls every strictly positive order without paying
for the value of the functional at the unit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {s : I → R} {x y : J → R} {z : K → R} {A B C : ℝ}

theorem tensorRead_step (L : R →ₗ[ℝ] ℝ) (x : J → R) (n : ℕ) (A : ℝ) :
    A^(2*(n+1)) * en (tensorRead L x (n+1)) =
    A^2 * ∑ i, A^(2*n) * en (tensorRead (wordShift L (x i)) x n) := by
  rw [Nat.mul_succ,pow_add,mul_comm (A^(2*n)),mul_assoc,← Finset.mul_sum]
  exact congrArg (A^2 * ·) (congrArg (A^(2*n) * ·) (wordReading_step x L n))

theorem readHead_source (hs : Deep P 1 s) (hp : P^(d+1) = ⊥)
    (A : ℝ) (L : R →ₗ[ℝ] ℝ) :
    A^2 * readHead d A s L s =
      ∑ n ∈ range d, A^(2*(n+1)) * en (tensorRead L s (n+1)) := by
  apply add_left_cancel (a := (L 1)^2)
  rw [readHead,← wordMeasure_step hs hp,wordMeasure,sum_range_succ',
    wordReading_zero,mul_zero,pow_zero,one_mul,add_comm]
  rfl

theorem ReadPrice.step (h : ReadPrice d A s x B) (hb : 0 ≤ B)
    (ih : ∀ L : R →ₗ[ℝ] ℝ, A^(2*n) * en (tensorRead L x n) ≤ B^n * wordMeasure d A s L)
    (L : R →ₗ[ℝ] ℝ) :
    A^(2*(n+1)) * en (tensorRead L x (n+1)) ≤
      B^(n+1) * (A^2 * readHead d A s L s) := by
  rw [tensorRead_step]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun i _ => ih (wordShift L (x i))) (sq_nonneg A))
  rw [← Finset.mul_sum]
  change A^2 * (B^n * readHead d A s L x) ≤ _
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h L) (pow_nonneg hb n)) (sq_nonneg A))
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem ReadPrice.iterate (hs : Deep P 1 s) (hp : P^(d+1) = ⊥)
    (h : ReadPrice d A s x B) (hb : 0 ≤ B) (n : ℕ) (L : R →ₗ[ℝ] ℝ) :
    A^(2*n) * en (tensorRead L x n) ≤ B^n * wordMeasure d A s L := by
  induction n generalizing L with
  | zero =>
    rw [mul_zero,pow_zero,one_mul,pow_zero,one_mul,wordMeasure_step hs hp]
    change en (wordReading x L 0) ≤ _
    rw [wordReading_zero]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (readHead_nonneg d A s L s))
  | succ n ih =>
    exact (h.step hb ih L).trans
      (mul_le_mul_of_nonneg_left (readHead_le hs hp A L) (pow_nonneg hb _))

theorem ReadPrice.iterate_pos (hs : Deep P 1 s) (hp : P^(d+1) = ⊥)
    (h : ReadPrice d A s x B) (hb : 0 ≤ B) (L : R →ₗ[ℝ] ℝ) (hn : 1 ≤ n) :
    A^(2*n) * en (tensorRead L x n) ≤ B^n *
      ∑ j ∈ range d, A^(2*(j+1)) * en (tensorRead L s (j+1)) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [← readHead_source hs hp]
    exact h.step hb (h.iterate hs hp hb n) L

end LogRank.Square.Fast.Brook
