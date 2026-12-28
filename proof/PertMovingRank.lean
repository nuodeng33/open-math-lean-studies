module

public import PertMoves

@[expose] public section
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
noncomputable section
theorem output_analytic (k : ℕ) :
    AnalyticAt ℝ (fun x : Raw45 => (rawData x).Y.coeff k) baseR := by
  have e := (eYout k).analyticAt baseR
  convert e using 1
  funext x
  rw [actual_raw_Y]
  exact (denotes_Yout x k).symm

theorem stackMoving_analytic (i j : ℝ) (ri : Example.R true i=0) (rj : Example.R true j=0) (u v : Raw45 → ℝ)
    (hu : AnalyticAt ℝ u baseR) (hv : AnalyticAt ℝ v baseR)
    (hu0 : u baseR = i) (hv0 : v baseR = j) :
    AnalyticAt ℝ (stackMoving u v) baseR := by
  apply analyticAt_pi_iff.mpr
  intro k
  by_cases h : k.val < 43
  · simpa [stackMoving,h] using output_analytic k.val
  · by_cases q : k.val = 43
    · simpa [stackMoving,h,q] using movingNormal_analytic i ri u hu hu0
    · simpa [stackMoving,h,q] using movingNormal_analytic j rj v hv hv0

theorem stackMoving_FDeriv_eq (i j : ℝ) (ri : Example.R true i=0) (rj : Example.R true j=0) (u v : Raw45 → ℝ)
    (hu : AnalyticAt ℝ u baseR) (hv : AnalyticAt ℝ v baseR)
    (hu0 : u baseR = i) (hv0 : v baseR = j) :
    fderiv ℝ (stackMoving u v) baseR = fderiv ℝ (fixedMap i j) baseR := by
  have hm := (stackMoving_analytic i j ri rj u v hu hv hu0 hv0).differentiableAt
  have hf : DifferentiableAt ℝ (fixedMap i j) baseR :=
    fixed_diff i j baseR
  apply ContinuousLinearMap.ext
  intro w
  funext k
  have hcomp : ∀ (G : Raw45 → Raw45), DifferentiableAt ℝ G baseR →
      fderiv ℝ (fun x => G x k) baseR = (ContinuousLinearMap.proj (R:=ℝ) k) ∘L fderiv ℝ G baseR := by
    intro G hG
    have h := (ContinuousLinearMap.proj (R:=ℝ) k).hasFDerivAt.comp baseR hG.hasFDerivAt
    exact h.fderiv
  have he : fderiv ℝ (fun x => stackMoving u v x k) baseR =
      fderiv ℝ (fun x => fixedMap i j x k) baseR := by
    unfold fixedMap
    by_cases h : k.val < 43
    · simp [stackMoving,h]
    · by_cases q : k.val = 43
      · simpa [stackMoving,h,q] using movingNormal_deriv i ri u hu hu0
      · simpa [stackMoving,h,q] using movingNormal_deriv j rj v hv hv0
  rw [hcomp _ hm,hcomp _ hf] at he
  exact congrArg (fun L : Raw45 →L[ℝ] ℝ => L w) he

theorem stackMoving_injective (i j : ℝ) (ri : Example.R true i=0) (rj : Example.R true j=0) (hne : i ≠ j) (u v : Raw45 → ℝ)
    (hu : AnalyticAt ℝ u baseR) (hv : AnalyticAt ℝ v baseR)
    (hu0 : u baseR = i) (hv0 : v baseR = j) :
    Function.Injective (fderiv ℝ (stackMoving u v) baseR) := by
  rw [stackMoving_FDeriv_eq i j ri rj u v hu hv hu0 hv0]
  exact fderiv_rank ri rj hne

#print axioms stackMoving_injective
end
end Chapter10.WeakJacobian.Paper.Pert
