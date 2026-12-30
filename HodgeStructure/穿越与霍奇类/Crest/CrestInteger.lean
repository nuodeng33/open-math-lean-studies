import CrestLocal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
open Polynomial IsCyclotomicExtension NumberField

namespace LocalArity
noncomputable section

theorem integer_branch {M : Ideal ℤ[X]} (hM : M.IsMaximal) {n : ℕ} (hn : 0 < n) :
    branch M (Ideal.span {cyclotomic n ℤ}) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero (n : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  let _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) := CyclotomicField.isCyclotomicExtension n ℚ
  let h := zeta_spec n ℚ (CyclotomicField n ℚ)
  let f : ℤ[X] →+* 𝓞 (CyclotomicField n ℚ) := (aeval h.toInteger).toRingHom
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨q,_,hq⟩ := h.integralPowerBasis.exists_eq_aeval x
    rw [h.integralPowerBasis_gen] at hq
    exact ⟨q,hq.symm⟩
  have hk : f.ker = Ideal.span {cyclotomic n ℤ} := by
    rw [← h.minpoly_toInteger]
    exact minpoly.ker_eval (h.toInteger_isPrimitiveRoot.isIntegral hn)
  rw [← hk]
  exact through f hs hM

end
end LocalArity
