import KSFullMetricOpen
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

namespace KSElliptic
open KSEnergy MeasureTheory
noncomputable section

variable {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [NormedAddCommGroup V] [NormedSpace ℝ V]
   [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- Linearized metric equation. A shifted invertible reference may
differ from the operator by a compact term. The energy on trace-free
sections detects the absence of parallel directions. -/
structure LinearData (μ : Measure X) (D : E →L[ℝ] V) where
  reference : E ≃L[ℝ] V
  compact : IsCompactOperator (reference.toContinuousLinearMap - D)
  gradient : E → X → ℝ
  pairing : V →ₗ[ℝ] E →ₗ[ℝ] ℝ
  squared : ∀ u x, 0 ≤ gradient u x
  parts : ∀ u, HasValue μ (gradient u) (pairing (D u) u)
  irreducible : ∀ u, (∀ x, gradient u x = 0) → u = 0

theorem bijectiveInvertible [CompleteSpace E] [CompleteSpace V]
    {D : E →L[ℝ] V} (h : Function.Bijective D) : D.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2),rfl⟩

theorem compactAlternative [CompleteSpace E]
    (K : E →L[ℝ] E) (hc : IsCompactOperator K) (h : ∀ x, K x = x → x=0) :
    Function.Bijective ((1:E →L[ℝ] E)-K) := by
  rcases hc.hasEigenvalue_or_mem_resolventSet (one_ne_zero (α:=ℝ)) with e|u
  · obtain ⟨x,hx⟩ := e.exists_hasEigenvector
    have k : K x = x := hx.apply_eq_smul.trans (one_smul _ _)
    exact False.elim (hx.2 (h x k))
  rw [spectrum.mem_resolventSet_iff,map_one,ContinuousLinearMap.isUnit_iff_bijective] at u
  exact u

namespace LinearData
variable {D : E →L[ℝ] V} (P : LinearData μ D)
variable [μ.IsOpenPosMeasure]
include P

theorem kernel (x : E) (hx : D x = 0) : x = 0 := by
  have z := P.parts x
  rw [hx,map_zero,LinearMap.zero_apply] at z
  exact P.irreducible _ (z.zero (P.squared _))

theorem injective : Function.Injective D :=
  (injective_iff_map_eq_zero D).mpr P.kernel

variable [CompleteSpace E]

theorem bijective : Function.Bijective D := by
  let K := P.reference.symm.toContinuousLinearMap.comp (P.reference.toContinuousLinearMap-D)
  have hk : IsCompactOperator K := P.compact.clm_comp P.reference.symm.toContinuousLinearMap
  have r (x : E) : P.reference (K x) = P.reference x - D x := by
    simp [K]
  have z (x : E) (h : K x = x) : x = 0 := by
    apply P.kernel
    have e := r x
    rw [h] at e
    exact (sub_eq_self.mp e.symm)
  have sur := (compactAlternative K hk z).2
  refine ⟨P.injective,?_⟩
  intro y
  obtain ⟨x,hx⟩ := sur (P.reference.symm y)
  have q := congrArg P.reference hx
  change P.reference (x-K x) = _ at q
  rw [map_sub,r,
    sub_sub_cancel,P.reference.apply_symm_apply] at q
  exact ⟨x,q⟩

theorem invertible [CompleteSpace V] : D.IsInvertible := bijectiveInvertible P.bijective

end LinearData
end
end KSElliptic
