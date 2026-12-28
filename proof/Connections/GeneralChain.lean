module

public import Connections.SecondTermInputs
import all Connections.OneHoleSpace

/-! Two successive polynomial square roots at infinity give a real
construction from the full space of degrees at most d. Only products
of available polynomials count. -/

public section

namespace MultiplicationBudget.GeneralChain
open Polynomial AlgebraicBoundary
noncomputable section

private theorem prepare_powers {p : ℝ[X]} {n : ℕ} (k : ℕ)
    (rest : ∀ V : Space ℝ, (∀ i ≤ k+1, X^i ∈ V) → Computes V n p) :
    Computes (inputs ℝ) (n+k) p := by
  induction k generalizing n with
  | zero =>
    apply rest
    intro i hi
    interval_cases i <;> simp only [pow_zero,pow_one] <;> exact Submodule.subset_span (by simp)
  | succ k ih =>
    rw [show n+(k+1) = n+1+k by omega]
    apply ih
    intro V pow
    have x : X ∈ V := by simpa using pow 1 (by omega)
    apply OneHole.gate (pow (k+1) le_rfl) x
    intro W incl top
    apply rest
    intro i hi
    by_cases low : i ≤ k+1
    · exact incl (pow i low)
    rw [show i = k+1+1 by omega, pow_succ]
    exact top

theorem prepare {p : ℝ[X]} {n d : ℕ} (pos : 0 < d)
    (rest : ∀ V : Space ℝ, (∀ q : ℝ[X], q.natDegree ≤ d → q ∈ V) → Computes V n p) :
    Computes (inputs ℝ) (n+(d-1)) p := by
  apply prepare_powers
  intro V pow
  apply rest
  intro q hq
  have repr : q = ∑ i ∈ Finset.range (d+1), C (q.coeff i)*X^i :=
    q.as_sum_range_C_mul_X_pow' (by omega)
  rw [repr]
  apply V.sum_mem
  intro i hi
  rw [← smul_eq_C_mul]
  exact V.smul_mem _ (pow i (by have := Finset.mem_range.mp hi; omega))

theorem finish_double {d : ℕ} (pos : 0 < d) (y : ℝ[X])
    (hd : y.natDegree ≤ 4*d) (hc : y.coeff (4*d) = 1) :
    Computes (inputs ℝ) (d+1) y := by
  rw [show 4*d = 2*(2*d) by omega] at hd hc
  obtain ⟨J,hj,hl,hr⟩ := OneHole.polynomial_root_at (by omega : 0 < 2*d) y hd hc
  let S := J + (J^2-y)
  have ds : S.natDegree ≤ 2*d := (natDegree_add_le ..).trans (max_le hj hr.le)
  have cs : S.coeff (2*d) = 1 := by
    unfold S
    rw [coeff_add, hl, coeff_eq_zero_of_natDegree_lt hr, add_zero]
  obtain ⟨K,hk,_,hw⟩ := OneHole.polynomial_root_at pos S ds cs
  rw [show d+1 = 2+(d-1) by omega]
  apply prepare pos
  intro V mem
  have x : X^d ∈ V := mem _ (by simp)
  have div : J /ₘ X^d ∈ V := mem _ (by
    rw [natDegree_divByMonic J (monic_X_pow d), natDegree_X_pow]
    omega)
  have rem : J %ₘ X^d ∈ V := mem _ (by
    simpa only [natDegree_X_pow] using natDegree_modByMonic_le J (monic_X_pow d))
  apply OneHole.gate x div
  intro W incl prod
  have j : J ∈ W := by
    have t := W.add_mem (incl rem) prod
    rwa [modByMonic_add_div] at t
  have k := incl (mem K hk)
  apply OneHole.gate (W.sub_mem j k) (W.add_mem j k)
  intro Z up last
  apply Computes.finish
  have t := Z.add_mem (Z.add_mem last (up j)) (up (incl (mem _ hw.le)))
  have e : (J-K)*(J+K) + J + (K^2-S) = y := by unfold S; ring
  rwa [e] at t

theorem four_times {d : ℕ} (pos : 0 < d) (p : ℝ[X]) (hp : p.natDegree = 4*d) :
    Computes (inputs ℝ) (d+1) p := by
  let L := p.coeff (4*d)
  have ln : L ≠ 0 := by
    unfold L
    rw [← hp, coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro he
    rw [he, natDegree_zero] at hp
    omega
  have dy : (L⁻¹ • p).natDegree ≤ 4*d := (natDegree_smul_le _ _).trans hp.le
  have top : (L⁻¹ • p).coeff (4*d) = 1 := by
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ ln
  have h := (finish_double pos _ dy top).scaleOutput L
  rwa [smul_inv_smul₀ ln] at h

theorem real_bound {k : ℕ} (pos : 0 < k) : 4*k ≤ d (k+1) := by
  apply (d_greatest _).2
  apply of_exact
  intro p _ hp
  exact ⟨_,le_rfl,four_times pos p hp⟩

end
end MultiplicationBudget.GeneralChain
