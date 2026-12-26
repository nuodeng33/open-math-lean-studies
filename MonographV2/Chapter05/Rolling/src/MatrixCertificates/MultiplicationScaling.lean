module

public import MatrixCertificates.MultiplicationDegree
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

namespace MultiplicationBudget
open Polynomial

noncomputable def inputs (K : Type*) [Field K] : Space K := Submodule.span K {1, X}

theorem Computes.linearImage {K : Type*} [Field K] {V : Space K} {n : ℕ} {p : K[X]}
    (prog : Computes V n p) (T : K[X] →ₐ[K] K[X]) :
    ∀ (W : Space K), (∀ v ∈ V, T v ∈ W) → Computes W n (T p) := by
  induction prog with
  | finish hp => exact fun W h => .finish (h _ hp)
  | @gate V n p f g hf hg rest ih =>
    intro W incl
    apply Computes.gate (incl _ hf) (incl _ hg)
    apply ih
    intro u hu
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_add, map_smul, map_mul]
    apply Submodule.add_mem
    · exact Submodule.mem_sup_left (incl _ hv)
    · exact Submodule.mem_sup_right (Submodule.smul_mem _ a
        (Submodule.subset_span (Set.mem_singleton _)))

theorem Computes.rescaleInput {K : Type*} [Field K] {n : ℕ} {p : K[X]}
    (prog : Computes (inputs K) n p) (s : K) :
    Computes (inputs K) n (p.comp (C s * X)) := by
  rw [comp_eq_aeval]
  apply prog.linearImage
  change inputs K ≤ Submodule.comap (aeval (C s * X)).toLinearMap (inputs K)
  apply Submodule.span_le.mpr
  intro v hv
  rcases hv with h | h
  · subst v
    change aeval (C s * X) 1 ∈ inputs K
    rw [map_one]
    exact Submodule.subset_span (by simp)
  · obtain rfl : v = X := h
    change aeval (C s * X) X ∈ inputs K
    rw [aeval_X, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ s (Submodule.subset_span (by simp))

theorem Computes.scaleOutput {K : Type*} [Field K] {V : Space K} {n : ℕ} {p : K[X]}
    (prog : Computes V n p) (s : K) : Computes V n (s • p) := by
  induction prog with
  | finish hp => exact .finish (Submodule.smul_mem _ s hp)
  | gate hf hg _ ih => exact .gate hf hg ih

/-- A coefficient neighborhood of the monomial yields *exact* coverage of all
real polynomials of the same degree with the identical multiplication budget.
The construction uses only a rescaling of the input and a scalar output. -/
theorem exact_coverage_of_local_monomial {degree gates : ℕ} {ε : ℝ} (hε : 0 < ε)
    (localCover : ∀ q : ℝ[X], q.natDegree ≤ degree →
      (∀ i ≤ degree, |q.coeff i - (X^degree : ℝ[X]).coeff i| ≤ ε) →
      Computes (inputs ℝ) gates q) (p : ℝ[X]) (hp : p.natDegree = degree) (hne : p ≠ 0) :
    Computes (inputs ℝ) gates p := by
  let L := p.leadingCoeff
  have hL : L ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  let M : ℝ := 1 + ∑ j ∈ Finset.range (degree+1), |p.coeff j / L|
  have hM : 0 < M := by dsimp [M]; positivity
  let t := min 1 (ε/M)
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε hM)
  have ht1 : t ≤ 1 := min_le_left ..
  have hεt : M*t ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (min_le_right ..)
  let q := (t^degree / L) • p.comp (C t⁻¹ * X)
  have cf (i : ℕ) : q.coeff i = (t^degree / L) * (p.coeff i * t⁻¹^i) := by
    simp [q]
  have bound : q.natDegree ≤ degree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [cf, coeff_eq_zero_of_natDegree_lt (hp ▸ hi), zero_mul, mul_zero]
  have near : ∀ i ≤ degree, |q.coeff i - (X^degree : ℝ[X]).coeff i| ≤ ε := by
    intro i hi
    have normCf : q.coeff i = p.coeff i / L * t^(degree-i) := by
      have ex := Nat.sub_add_cancel hi
      have hpow : t^(degree-i) * t^i = t^degree := by rw [← pow_add, ex]
      rw [cf, inv_pow, ← hpow]
      field_simp
    rw [normCf]
    by_cases eqd : i = degree
    · subst i
      have lc : p.coeff degree = L := hp ▸ coeff_natDegree
      simp [lc, hL, hε.le]
    · have hpow : t^(degree-i) ≤ t := by
        simpa using (pow_le_pow_of_le_one ht.le ht1 (m:=1) (n:=degree-i) (by omega))
      have hM' : |p.coeff i / L| ≤ M := by
        have hmem : i ∈ Finset.range (degree+1) := Finset.mem_range.mpr (by omega)
        have hh := Finset.single_le_sum (s := Finset.range (degree+1))
          (f := fun j => |p.coeff j / L|) (fun j _ => abs_nonneg _) hmem
        dsimp [M]
        linarith
      simp only [coeff_X_pow, ite_eq_right eqd, sub_zero, abs_mul,
        abs_of_nonneg (pow_nonneg ht.le _)]
      exact (mul_le_mul hM' hpow (pow_nonneg ht.le _) hM.le).trans hεt
  have full := ((localCover q bound near).rescaleInput t).scaleOutput (L/t^degree)
  have recover : (L/t^degree) • q.comp (C t * X) = p := by
    ext i
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, comp_C_mul_X_coeff, cf, inv_pow]
    field_simp
  exact recover ▸ full

#print axioms exact_coverage_of_local_monomial
end MultiplicationBudget
