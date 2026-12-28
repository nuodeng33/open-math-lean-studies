module

public import Connections.OneHoleSolve
public import Connections.FiveUpper
public import MatrixCertificates.Degree30Membership

/-! Real and algebraic boundaries at five gates. The construction is
exact after perturbing one coefficient away from a single exceptional
value. This suffices for same-degree density. -/

public section

namespace MultiplicationBudget.OneHole
open Polynomial AlgebraicBoundary
noncomputable section

/-- For each leading-nonzero target of degree 20, all but at most one
value of the perturbation at degree nine have a five-product program. -/
theorem all_but_one (p : ℝ[X]) (hp : p.natDegree = 20) :
    ∃ c : ℝ, ∀ t : ℝ, t ≠ c → Computes (inputs ℝ) 5 (p + C t * X^9) := by
  let L := p.coeff 20
  have ln : L ≠ 0 := by
    unfold L
    rw [← hp, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro he; simp [he] at hp)
  let y := L⁻¹ • p
  have dy : y.natDegree ≤ 20 := (natDegree_smul_le _ _).trans hp.le
  have top : y.coeff 20 = 1 := by
    rw [show y = L⁻¹ • p from rfl, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ ln
  obtain ⟨J,hd,lc,hr⟩ := polynomial_root y dy top
  refine ⟨(J^2-y).coeff 9 * L, ?_⟩
  intro t ht
  let z := y + C (t/L) * X^9
  have sub : J^2-z = (J^2-y) - C (t/L) * X^9 := by unfold z; abel
  have deg : (J^2-z).natDegree ≤ 9 := by
    rw [sub]
    apply (natDegree_sub_le ..).trans
    apply max_le hr
    exact (natDegree_mul_le ..).trans (by simp)
  have nonzero : (J^2-z).coeff 9 ≠ 0 := by
    rw [sub, coeff_sub, coeff_C_mul_X_pow, ite_eq_left rfl]
    exact sub_ne_zero.mpr fun he => ht ((div_eq_iff ln).mp he.symm)
  have program := (solve hd lc deg nonzero).scaleOutput L
  have unscale : L • z = p + C t * X^9 := by
    rw [show z = y + C (t/L) * X^9 from rfl, smul_add]
    have back : L • y = p := smul_inv_smul₀ ln p
    rw [back, smul_eq_C_mul, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ ln]
  rwa [unscale] at program

/-- A vector with nonzero last coordinate is represented by a genuine
nonzero polynomial of exactly the prescribed degree, including r = 0. -/
theorem realize {r : ℕ} (v : Fin (r+1) → ℝ) (hv : v (Fin.last r) ≠ 0) :
    ∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree = r ∧ ∀ i : Fin (r+1), v i = p.coeff i := by
  let p := Degree30.readPoly (List.ofFn v)
  have entries (i : Fin (r+1)) : v i = p.coeff i := by
    unfold p
    rw [Degree30.read_coeff, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt)]
    simp only [Option.getD_some, List.getElem_ofFn]
  have nz : p.coeff r ≠ 0 := by exact (entries (Fin.last r)) ▸ hv
  refine ⟨p, fun e => nz (by rw [e,coeff_zero]), le_antisymm ?_ (le_natDegree_of_ne_zero nz), entries⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  unfold p
  rw [Degree30.read_coeff, List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]
  rfl

theorem covered_twenty : DenseAt 5 20 := by
  intro v lead
  obtain ⟨p,_,dp,entries⟩ := realize v lead
  obtain ⟨c,program⟩ := all_but_one p dp
  rw [exact_of_positive (by decide : 0 < 20), Metric.mem_closure_iff]
  intro ε hε
  have choose : ∃ t : ℝ, t ≠ c ∧ |t| < ε := by
    by_cases zero : c = 0
    · refine ⟨ε/2, by rw [zero]; positivity, ?_⟩
      rw [abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · exact ⟨0,Ne.symm zero,by simpa using hε⟩
  obtain ⟨t,avoid,small⟩ := choose
  let q := p + C t*X^9
  have dq : q.natDegree = 20 := by
    have low : (C t*X^9).natDegree < p.natDegree :=
      (natDegree_mul_le ..).trans_lt (by rw [dp]; simp)
    exact (natDegree_add_eq_left_of_natDegree_lt low).trans dp
  refine ⟨fun i => q.coeff i, ⟨q, 5, le_rfl, program t avoid, dq, fun _ => rfl⟩, ?_⟩
  apply (dist_pi_lt_iff hε).mpr
  intro i
  rw [Real.dist_eq, entries, show q = p + C t * X^9 from rfl, coeff_add, coeff_C_mul_X_pow]
  by_cases h : i.val = 9
  · simpa [h] using small
  · simp [h,hε]

theorem d_five : d 5 = 20 :=
  le_antisymm FiveUpper.real_le_twenty ((d_greatest 5).2 covered_twenty)

theorem D_five : D 5 = 20 :=
  le_antisymm FiveUpper.algebraic_le_twenty (d_five ▸ d_le_D 5)

end
end MultiplicationBudget.OneHole
