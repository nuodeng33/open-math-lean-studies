import KSFullConstantClass

namespace KSTorus.Mark
open KSFull KSClifford
open scoped Matrix Manifold ContDiff
noncomputable section
variable (P : M32)

def dExp (v : P.Space) :=
  ((P.trivial (P.exp v)).symm.toContinuousLinearMap).comp
    (tangentSpaceCastModel 𝓘(ℂ,P.Space) v).toContinuousLinearMap

theorem expDerivative (v : P.Space) :
    HasMFDerivAt 𝓘(ℂ,P.Space) 𝓘(ℂ,P.Space) P.exp v (P.dExp v) := by
  refine ⟨P.expContinuous.continuousAt,?_⟩
  have t := P.transition (P.source (P.exp v))
  have h : HasFDerivAt (fun z => P.chart (P.exp v) (P.exp v) + (z-v))
      (ContinuousLinearMap.id ℂ P.Space) v :=
    ((hasFDerivAt_id _).sub_const _).const_add _
  have k : HasFDerivAt (fun z => P.chart (P.exp v) (P.exp z))
      (ContinuousLinearMap.id ℂ P.Space) v :=
    h.congr_of_eventuallyEq t
  exact k.hasFDerivWithinAt

def vectorAt (v : P.Space) (t : C → ℝ) : P.TV (P.exp v) :=
  mfderiv 𝓘(ℂ,P.Space) 𝓘(ℂ,P.Space) P.exp v
    ((tangentSpaceCastModel 𝓘(ℂ,P.Space) v).symm (P.home t))

theorem recover (v : P.Space) (t : C → ℝ) :
    P.realAt (P.exp v) (P.vectorAt v t) = t := by
  rw [vectorAt,(P.expDerivative v).mfderiv]
  change P.home.symm (P.trivial (P.exp v) ((P.trivial (P.exp v)).symm
    (tangentSpaceCastModel 𝓘(ℂ,P.Space) v ((tangentSpaceCastModel 𝓘(ℂ,P.Space) v).symm
      (P.home t))))) = t
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,
       P.home.symm_apply_apply]

theorem expPull (x : C → ℝ) (v : Fin 4 → C → ℝ) :
    P.formAt (P.exp (P.home x)) (fun i => P.vectorAt (P.home x) (v i)) =
      invariantZ x v := by
  change formFour (fun i => P.realAt _ (P.vectorAt _ (v i))) = formFour v
  simp only [P.recover]

/-- Pullback to the universal covering coordinates agrees with the
non-exact periodic form, at every point and on all real tangent vectors. -/
theorem noPeriodicPrimitive :
    ¬∃ w : (C → ℝ) → Flat C 3, ContDiff ℝ 1 w ∧ periodic w ∧
      ∀ x v, extDeriv w x v =
        P.formAt (P.exp (P.home x)) (fun i => P.vectorAt (P.home x) (v i)) := by
  rintro ⟨w,hw,hp,e⟩
  apply markedClass.2.2.2
  refine ⟨w,hw,hp,?_⟩
  funext x
  exact ContinuousAlternatingMap.ext fun v => (e x v).trans (P.expPull x v)

end
end KSTorus.Mark
