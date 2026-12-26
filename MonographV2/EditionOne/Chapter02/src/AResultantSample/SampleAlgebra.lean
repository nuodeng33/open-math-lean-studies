module

public import AResultant.Count
public import Mathlib.Tactic.Ring

/-! Independent sample package, generic consequences of an exact certificate.
    Draft: all the statements have explicit hypotheses, to be discharged by the concrete sample. -/
@[expose] public section
namespace MultiplicationBudget.AResultant.SampleAlgebra
open Polynomial Matrix
noncomputable section

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

theorem determinant_dvd_of_unit_column (A : Matrix n n R) (c : R) (v : n → R) (a : n)
    (ha : IsUnit (v a)) (h : ∀ i, c ∣ combination A v i) : c ∣ A.det := by
  obtain ⟨s,hs⟩ := factor_column A v c h
  have he : (A.updateCol a (combination A v)).det = v a • A.det := by
    unfold combination
    rw [det_updateCol_sum]
  rw [hs, det_updateCol_smul, smul_eq_mul] at he
  exact (ha.dvd_mul_left).mp ⟨(A.updateCol a s).det,he.symm⟩

variable {K : Type*} [Field K]

theorem coprime_of_constant_identity (a b f g : K[X]) (d : K) (hd : d ≠ 0)
    (he : a*f+b*g = C d) : IsCoprime f g := by
  refine ⟨C d⁻¹*a,C d⁻¹*b,?_⟩
  calc
    (C d⁻¹*a)*f+(C d⁻¹*b)*g = C d⁻¹ * (a*f+b*g) := by ring
    _ = 1 := by rw [he, ← C_mul, inv_mul_cancel₀ hd, C_1]

theorem quotient_conditions (p : Pencil K) (h : p.Bounds) (hc : IsCoprime p.c p.c.derivative)
    (H : K[X]) (hdeg : H.natDegree = 22) (hH : H ∣ p.res) (hres : p.res ≠ 0)
    (hHc : IsCoprime H p.c) (hsep : H.Separable) :
    p.Q.natDegree = 22 ∧ IsCoprime p.Q p.c ∧ p.Q.Separable := by
  have hQne : p.Q ≠ 0 := by
    intro hz
    exact hres (by rw [p.factorization h hc, hz, mul_zero])
  have hd : H ∣ p.c ^ 8 * p.Q := by rwa [← p.factorization h hc]
  obtain ⟨v,hv⟩ := hHc.pow_right.dvd_of_dvd_mul_left hd
  have hvne : v ≠ 0 := by
    intro hz
    exact hQne (by rw [hv,hz,mul_zero])
  have hHne : H ≠ 0 := by intro hz; simp [hz] at hdeg
  have he : p.Q.natDegree = 22 + v.natDegree := by
    rw [hv,natDegree_mul hHne hvne,hdeg]
  have hle := p.degree22 h hc
  have hvd : v.natDegree = 0 := by omega
  have hvC : v = C (v.coeff 0) := eq_C_of_natDegree_eq_zero hvd
  have hu : IsUnit (C (v.coeff 0)) := by
    apply isUnit_C.mpr
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact hvne (by rw [hvC,hz,C_0])
  refine ⟨by omega, ?_, ?_⟩
  · rw [hv,hvC]
    exact (isCoprime_mul_unit_right_left hu _ _).2 hHc
  · change IsCoprime p.Q p.Q.derivative
    rw [hv,hvC,derivative_mul,derivative_C,mul_zero,add_zero]
    exact (isCoprime_mul_unit_right hu _ _).2 hsep

end
end MultiplicationBudget.AResultant.SampleAlgebra
