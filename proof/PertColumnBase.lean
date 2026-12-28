module

public import WeakPaperJetModel
public import PertTop
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Chapter10.WeakJacobian.Paper.Pert
open Polynomial
open scoped Polynomial
def baseQ : Fin 45 → ℚ := fun i =>
  ([(2 : ℚ), (2 : ℚ), (6 : ℚ), (6 : ℚ), (-4 : ℚ), (35/2 : ℚ), (0 : ℚ), (4 : ℚ), (3 : ℚ), (2 : ℚ), (0 : ℚ), (3 : ℚ), (11/6 : ℚ), (1 : ℚ), (1 : ℚ), (41/20 : ℚ), (0 : ℚ), (9/2 : ℚ), (-1249999998958439/900000000000000 : ℚ), (1450000001041561/900000000000000 : ℚ), (-428000000004203/480000000000000 : ℚ), (13/10 : ℚ), (1/2 : ℚ), (2 : ℚ), (-739999999979687/360000000000000 : ℚ), (250000000020313/360000000000000 : ℚ), (-1540000002263239/2400000000000000 : ℚ), (1 : ℚ), (-1 : ℚ), (4 : ℚ), (-2 : ℚ), (0 : ℚ), (-2 : ℚ), (-3 : ℚ), (0 : ℚ), (4 : ℚ), (-2 : ℚ), (0 : ℚ), (-3 : ℚ), (-3 : ℚ), (1 : ℚ), (3 : ℚ), (4 : ℚ), (-3 : ℚ), (1 : ℚ)] : List ℚ).getD i.val 0
def unitQ (j : Fin 45) : Fin 45 → ℚ := fun i => if i=j then 1 else 0
noncomputable def expectedColumn (j : Fin 45) : ℚ[X] :=
  ∑ k ∈ Finset.range 43, monomial k (Chapter10.SevenMarkRationalCertificate.entry Perturbed.Tab.top k j.val)
theorem expectedColumn_coeff (j : Fin 45) {k : ℕ} (h : k < 43) :
    (expectedColumn j).coeff k =
      Chapter10.SevenMarkRationalCertificate.entry Perturbed.Tab.top k j.val := by
  rw [expectedColumn, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b hb hn
    simp [hn]
  · intro hn
    exact (hn (Finset.mem_range.mpr h)).elim
theorem expectedColumn_high (j : Fin 45) {k : ℕ} (h : 43 ≤ k) :
    (expectedColumn j).coeff k = 0 := by
  rw [expectedColumn, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  apply Finset.sum_eq_zero
  intro b hb
  rw [Polynomial.coeff_monomial_of_ne]
  have hb' := Finset.mem_range.mp hb
  omega
#print axioms expectedColumn_high
#print axioms expectedColumn_coeff
end Chapter10.WeakJacobian.Paper.Pert
