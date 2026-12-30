import KSFinalMtDiscriminant
import KSFinalRjBasic

namespace KSFinal
namespace MomentTrace

open RamifiedJet PowerSeries

variable {K : Type*} [Field K] {n j : ℕ}

/-- Highest surviving coefficient on the actual power-series quotient. -/
noncomputable def topCoeff (K : Type*) [Field K] (j : ℕ) : Jet K j →ₗ[K] K :=
  ((cut K j).restrictScalars K).liftQ (coeff j) (by
    intro f hf
    change f ∈ cut K j at hf
    rw [cut, Ideal.mem_span_singleton, X_pow_dvd_iff] at hf
    exact hf j (by omega))

theorem top_apply (f : K⟦X⟧) : topCoeff K j (jet K j f) = coeff j f := rfl

theorem top_faithful (z : Jet K j) (h : ∀ a, topCoeff K j (a * z) = 0) : z = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.Quotient.eq_zero_iff_mem, cut, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro i hi
  have hz := h (jet K j (X ^ (j-i)))
  change topCoeff K j (jet K j _ * jet K j f) = 0 at hz
  rw [← map_mul, top_apply] at hz
  have he := coeff_X_pow_mul f (j-i) i
  rw [show i + (j-i) = j by omega] at he
  exact he.symm.trans hz

noncomputable def shorter (K : Type*) [Field K] (hle : j ≤ n) :
    Jet K n →+* Jet K j :=
  Ideal.Quotient.lift (cut K n) (jet K j) (by
    intro f hf
    rw [cut, Ideal.mem_span_singleton] at hf
    rw [jet, Ideal.Quotient.eq_zero_iff_mem, cut, Ideal.mem_span_singleton]
    exact (pow_dvd_pow X (Nat.succ_le_succ hle)).trans hf)

theorem shorter_jet (hle : j ≤ n) (f : K⟦X⟧) :
    shorter K hle (jet K n f) = jet K j f := rfl

theorem shorter_kernel (hle : j ≤ n) (a : Jet K n) (h : shorter K hle a = 0) :
    t K n ^ (j+1) ∣ a := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  change jet K j f = 0 at h
  rw [jet, Ideal.Quotient.eq_zero_iff_mem, cut, Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨jet K n c, ?_⟩
  change jet K n f = _
  rw [hc, map_mul, map_pow, t]

theorem residue_top (hle : j ≤ n) (f : K⟦X⟧) :
    topCoeff K j (jet K j f * shorter K hle (t K n ^ j)) = coeff 0 f := by
  change topCoeff K j (jet K j f * shorter K hle (jet K n X ^ j)) = _
  rw [← map_pow, shorter_jet, ← map_mul, top_apply]
  simpa using coeff_mul_X_pow f j 0

end MomentTrace
end KSFinal
