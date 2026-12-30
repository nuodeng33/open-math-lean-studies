import KSFullAlternating

namespace KSTorus
open KSClifford KSFull
open scoped Matrix Manifold ContDiff
noncomputable section

namespace Mark
variable (P : M32)

def realAt (x : T C) : P.TV x →L[ℝ] (C → ℝ) :=
  (⟨P.realModel.symm.toLinearMap,P.home.symm.continuous⟩ :
     P.Space →L[ℝ] (C → ℝ)).comp ((P.trivial x).toContinuousLinearMap.restrictScalars ℝ)

def formAt (x : T C) : ContinuousAlternatingMap ℝ (P.TV x) ℝ (Fin 4) :=
  formFour.compContinuousLinearMap (P.realAt x)

theorem formAtValue (x : T C) (z : Fin 4 → P.TV x) :
    P.formAt x z = P.quartic x (zL ℝ) (z 0) (z 1) (z 2) (z 3) := rfl

theorem addDerivative (b x : T C) :
    HasMFDerivAt 𝓘(ℂ,P.Space) 𝓘(ℂ,P.Space) (fun y => b+y) x
     ((P.trivial (b+x)).symm.toContinuousLinearMap.comp (P.trivial x).toContinuousLinearMap) := by
  refine ⟨(continuous_const.add continuous_id).continuousAt,?_⟩
  let f := fun z => P.chart b b + z
  have hf : HasFDerivAt f (ContinuousLinearMap.id ℂ P.Space) (P.chart x x) :=
    (hasFDerivAt_id _).const_add _
  have w : P.exp (f (P.chart x x)) = b+x := by unfold f; rw [map_add,P.expHere,P.expHere]
  have s : P.exp (f (P.chart x x)) ∈ (P.chart (b+x)).source := by rw [w]; exact P.source _
  have a := P.transition s
  have h0 : HasFDerivAt (fun z =>
     P.chart (b+x) (P.exp (f (P.chart x x))) + (f z - f (P.chart x x)))
     (ContinuousLinearMap.id ℂ P.Space) (P.chart x x) :=
    (hf.sub_const _).const_add _
  have k : HasFDerivAt (fun z => P.chart (b+x) (P.exp (f z)))
      (ContinuousLinearMap.id ℂ P.Space) (P.chart x x) :=
    h0.congr_of_eventuallyEq (hf.continuousAt.eventually a)
  simp only [f,map_add,P.expHere] at k
  change HasFDerivWithinAt (fun z => P.chart (b+x) (b+(P.chart x).symm z))
      (ContinuousLinearMap.id ℂ P.Space) _ (P.chart x x)
  rw [P.chartInverse]
  exact k.hasFDerivWithinAt

theorem translation (b x : T C) (z : Fin 4 → P.TV x) :
    let f := mfderiv 𝓘(ℂ,P.Space) 𝓘(ℂ,P.Space) (fun y => b+y) x
    P.formAt (b+x) (fun i => f (z i)) = P.formAt x z := by
  simp only [P.formAtValue,(P.addDerivative b x).mfderiv,quartic,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

end Mark

theorem pullForm {P U : M32} {w : FourWord} {Z : KSClifford.Mat ℤ C} {r : ℕ}
    (i : Isogeny P U Z) (h : Q Z = (r:ℚ) • actual.operator w)
    (x : T C) (z : Fin 4 → P.TV x) :
    let f := mfderiv 𝓘(ℂ,P.Space) 𝓘(ℂ,U.Space) (induce Z) x
    U.formAt (induce Z x) (fun j => f (z j)) =
      ((r:ℝ)^4 * (actual.multiplier w:ℝ)^2) * P.formAt x z :=
  i.pullbackFour (clearedQuartic w h).2 x _ _ _ _

end
end KSTorus
