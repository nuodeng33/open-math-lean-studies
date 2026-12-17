module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! The physical collocation matrix and its inverse, using actual Lagrange
basis integrals on arbitrary real distinct nonzero nodes. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def collocationQ (c : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∫ t in (0:ℝ)..c i, (Lagrange.basis Finset.univ c j).eval t

def nodalInverse (c : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => (X * Lagrange.basis Finset.univ c j).derivative.eval (c i) / c j

theorem collocation_mul_nodalInverse (c : ι → ℝ) (hc : Function.Injective c)
    (hn : ∀ i, c i ≠ 0) :
    collocationQ c * nodalInverse c = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  let L (k : ι) := Lagrange.basis (Finset.univ : Finset ι) c k
  let P : ℝ[X] := X * L j
  have hb : (L j).eval (c j) = 1 := Lagrange.eval_basis_self hc.injOn (Finset.mem_univ j)
  have hp : P ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (by
    intro hz
    rw [hz, Polynomial.eval_zero] at hb
    exact zero_ne_one hb)
  have hdc : P.degree = Fintype.card ι := by
    unfold P L
    rw [Polynomial.degree_mul, Polynomial.degree_X,
      Lagrange.degree_basis hc.injOn (Finset.mem_univ j), Finset.card_univ]
    have hpos : 0 < Fintype.card ι := by
      letI : Nonempty ι := ⟨j⟩
      exact Fintype.card_pos
    norm_cast
    omega
  have hd : P.derivative.degree < (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ, ← hdc]
    exact Polynomial.degree_derivative_lt hp
  have hpoly := Lagrange.eq_interpolate (f := P.derivative) hc.injOn hd
  have hsum (t : ℝ) : (∑ k : ι, (L k).eval t * (P.derivative.eval (c k) / c j)) =
      P.derivative.eval t / c j := by
    have ht : P.derivative.eval t = ∑ k : ι, P.derivative.eval (c k) * (L k).eval t := by
      simpa [Lagrange.interpolate_apply, eval_finsetSum, L] using congrArg (Polynomial.eval t) hpoly
    rw [ht, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hint (k : ι) : IntervalIntegrable
      (fun t : ℝ => (L k).eval t * (P.derivative.eval (c k) / c j))
      MeasureTheory.volume 0 (c i) :=
    ((continuous_iff_continuousAt.mpr (fun t => ((L k).hasDerivAt t).continuousAt)).mul
      continuous_const).intervalIntegrable ..
  change (∑ k : ι, (∫ t in (0:ℝ)..c i, (L k).eval t) *
      (P.derivative.eval (c k) / c j)) = _
  simp_rw [← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum (fun k _ => hint k)]
  simp_rw [hsum]
  rw [intervalIntegral.integral_div]
  have hin : ∫ t in (0:ℝ)..c i, P.derivative.eval t = P.eval (c i) - P.eval 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => P.hasDerivAt x)
      ((continuous_iff_continuousAt.mpr (fun t => (P.derivative.hasDerivAt t).continuousAt)).intervalIntegrable ..)
  rw [hin]
  simp only [P, eval_mul, eval_X, zero_mul, sub_zero]
  by_cases hij : i = j
  · subst i
    rw [hb, mul_one, div_self (hn j), Matrix.one_apply_eq]
  · have hz : (L j).eval (c i) = 0 := Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)
    rw [hz, mul_zero, zero_div, Matrix.one_apply_ne hij]

theorem collocation_inverse_eq (c : ι → ℝ) (hc : Function.Injective c)
    (hn : ∀ i, c i ≠ 0) :
    (collocationQ c)⁻¹ = nodalInverse c :=
  Matrix.inv_eq_right_inv (collocation_mul_nodalInverse c hc hn)

#print axioms IE28.collocation_mul_nodalInverse
#print axioms IE28.collocation_inverse_eq

end
end IE28
