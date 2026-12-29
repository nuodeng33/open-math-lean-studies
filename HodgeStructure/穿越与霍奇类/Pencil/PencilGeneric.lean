import PencilRational

open scoped Polynomial nonZeroDivisors
open PowerSeries Module Submodule
noncomputable section
namespace PencilRows.RationalJet

theorem series_ext {K : Type*} [Field K] [CharZero K] {y z : PowerSeries K}
    (hc : constantCoeff y = constantCoeff z) (hd : derivative y = derivative z) : y = z := by
  ext i
  cases i with
  | zero => rw [coeff_zero_eq_constantCoeff,hc]
  | succ i =>
    have hj := congrArg (coeff i) hd
    rw [coeff_derivative,coeff_derivative] at hj
    have hne : (↑i+1 : K) ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr i.succ_ne_zero
    exact mul_right_cancel₀ hne hj

variable (F : Type*) [Field F] [CharZero F]

theorem varTransport : taylorMap (diff F) RatFunc.X = C RatFunc.X + X := by
  apply series_ext
  · change constantCoeff (baseJet _ _) = _
    rw [shift_init,map_add,constantCoeff_C,constantCoeff_X,add_zero]
  change derivative (baseJet _ _) = _
  rw [shift_diff,diff_var,jet_one,map_add,derivative_C,derivative_X,zero_add]

theorem constTransport (c : F) : taylorMap (diff F) (RatFunc.C c) = C (RatFunc.C c) := by
  apply series_ext
  · change constantCoeff (baseJet _ _) = _
    rw [shift_init,constantCoeff_C]
  change derivative (baseJet _ _) = _
  rw [shift_diff,diff_const,map_zero,derivative_C]

theorem taylor_subst : taylorMap (diff F) = subst F := by
  apply IsLocalization.ringHom_ext F[X]⁰
  apply Polynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,RingHom.comp_apply,RatFunc.algebraMap_C,
      constTransport,subst_const]
  rw [RingHom.comp_apply,RingHom.comp_apply,RatFunc.algebraMap_X,
    varTransport,subst_var]

variable {ι τ : Type*} [Fintype ι]
  (A : Matrix ι ι (RatFunc F)) (Q : τ → ι → RatFunc F)

def differentialSystem (v : ι → RatFunc F) (y : ι → PowerSeries (RatFunc F)) : Prop :=
  (∀ i, constantCoeff (y i) = v i) ∧
  ∀ i, derivative (y i) = ∑ j, subst F (A i j) * y j

theorem solve (v : ι → RatFunc F) : ∃! y, differentialSystem F A v y := by
  have h := existence (diff F) A v
  simp only [System,taylor_subst] at h
  exact h

/-- Direct generic-point certificate with no abstract flow or differentiation assumptions. -/
theorem rational_criterion [Fintype τ] {W : Type*} [AddCommGroup W]
    [Module (RatFunc F) W] [FiniteDimensional (RatFunc F) W]
    (P : (ι → RatFunc F) →ₗ[RatFunc F] W) (ξ : W) :
    (∃ v y, differentialSystem F A v y ∧ P v = ξ ∧
      ∀ i, ∑ j, subst F (Q i j) * y j = 0) ↔
    let U := LinearMap.range ((dataMap (diff F) A Q).prod P)
    finrank (RatFunc F) ↥(U ⊔ span (RatFunc F) {(0,ξ)}) = finrank (RatFunc F) U := by
  have h := existence_iff_rank (diff F) A Q P ξ
  simp only [System,observe,taylor_subst] at h
  exact h

end PencilRows.RationalJet
end