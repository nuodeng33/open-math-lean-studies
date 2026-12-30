import KSFinalHdPrincipal
import KSFinalRjBasic
import Mathlib.RingTheory.PowerSeries.Inverse

namespace KSFinal
namespace OneDet

open PowerSeries RamifiedJet

variable {K : Type*} [Field K] [Algebra ℚ K]

noncomputable def coeffMap (D : Derivation ℚ K K) : K⟦X⟧ →ₗ[ℚ] K⟦X⟧ where
  toFun f := PowerSeries.mk fun i => D (coeff i f)
  map_add' := by intro f g; ext i; simp
  map_smul' := by
    intro a f
    ext i
    simp only [coeff_mk, coeff_smul, RingHom.id_apply]
    exact D.toLinearMap.map_smul a (coeff i f)

theorem read_coeff (D : Derivation ℚ K K) (f : K⟦X⟧) (i : ℕ) :
    coeff i (coeffMap D f) = D (coeff i f) :=
  coeff_mk i (fun j => D (coeff j f))

noncomputable def vertical (D : Derivation ℚ K K) :
    Derivation ℚ K⟦X⟧ K⟦X⟧ where
  toLinearMap := coeffMap D
  map_one_eq_zero' := by
    ext i
    rw [read_coeff, coeff_one]
    split <;> simp
  leibniz' := by
    intro f g
    rw [smul_eq_mul, smul_eq_mul, mul_comm g]
    ext i
    simp only [read_coeff, coeff_mul, map_sum, map_add, D.leibniz, smul_eq_mul,
      Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    exact mul_comm _ _

theorem vertical_preserves (D : Derivation ℚ K K) : Preserves (vertical D) := by
  intro f
  by_cases hf : f = 0
  · simp [hf]
  have hu := isUnit_divided_by_X_pow_order hf
  conv => lhs; rw [← X_pow_order_mul_divXPowOrder (f := f)]
  rw [hu.mul_right_dvd, X_pow_dvd_iff]
  intro i hi
  change coeff i (coeffMap D f) = 0
  rw [read_coeff, coeff_of_lt_order_toNat (φ := f) i hi, map_zero]

theorem series_minor (D : Derivation ℚ K K) (h : ℕ → K⟦X⟧)
    (hd : TaylorRule (vertical D) h) (d n : ℕ) :
    jet K n (leading h d) = 0 ↔
      ∀ f g : Fin d → ℕ, jet K n (minor h f g).det = 0 := by
  have hj (u : K⟦X⟧) : jet K n u = 0 ↔ X ^ (n+1) ∣ u := by
    rw [jet, Ideal.Quotient.eq_zero_iff_mem, cut, Ideal.mem_span_singleton]
  simp only [hj]
  exact simultaneous (vertical D) (vertical_preserves D) h hd d _

end OneDet
end KSFinal
