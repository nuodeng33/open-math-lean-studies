module

public import MovingScalarDerivative

@[expose] public section
namespace Chapter10.WeakJacobian.Paper
open Filter Topology
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
open scoped ContDiff
noncomputable section
set_option linter.unusedSimpArgs false
variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {p : P} {a : Q} {f : P × Q → ℝ} {u : P → Q}
theorem moving_vector_deriv_eq_fixed (hf : DifferentiableAt ℝ f (p,a))
    (hu : DifferentiableAt ℝ u p) (hu0 : u p = a)
    (hflat : ∀ q : Q, f (p,q) = 0) :
    fderiv ℝ (fun x => f (x,u x)) p = fderiv ℝ (fun x => f (x,a)) p := by
  let L := fderiv ℝ f (p,a)
  have hp : HasFDerivAt (fun q : Q => (p,q)) (ContinuousLinearMap.inr ℝ P Q) a :=
    (hasFDerivAt_const p a).prodMk (hasFDerivAt_id a)
  have he := hf.hasFDerivAt.comp a hp
  have hzero : HasFDerivAt (fun q : Q => f (p,q)) (0 : Q →L[ℝ] ℝ) a := by
    simpa [hflat] using (hasFDerivAt_const (0 : ℝ) a)
  have hl : L ∘L ContinuousLinearMap.inr ℝ P Q = 0 := he.unique hzero
  have hflat' (v : Q) : L (0,v) = 0 := congrArg (fun F : Q →L[ℝ] ℝ => F v) hl
  have homem : HasFDerivAt (fun x : P => (x,u x))
      ((ContinuousLinearMap.id ℝ P).prod (fderiv ℝ u p)) p :=
    (hasFDerivAt_id p).prodMk hu.hasFDerivAt
  have hbase : HasFDerivAt (fun x : P => (x,a)) (ContinuousLinearMap.inl ℝ P Q) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const a p)
  have hf' : HasFDerivAt f L (p,u p) := by simpa [hu0,L] using hf.hasFDerivAt
  have hm := hf'.comp p homem
  have hc := hf.hasFDerivAt.comp p hbase
  simp only [Function.comp_def] at hm hc
  rw [hm.fderiv,hc.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change L (v, fderiv ℝ u p v) = L (v,0)
  have eq : (v,fderiv ℝ u p v) = (v,0)+(0,fderiv ℝ u p v) := by simp
  rw [eq,map_add,hflat',add_zero]

def pairNormal (z : Raw45 × (ℝ × ℝ)) : ℝ :=
  actualNumerator z.1 z.2.1 - z.2.2 * actualDelta z.1 z.2.1

theorem pairNormal_flat (q : ℝ × ℝ) : pairNormal (centerR,q) = 0 := by
  unfold pairNormal actualNumerator actualDelta
  dsimp only
  rw [base_eq,Example.axes_eq,Example.row_eq]
  norm_num

set_option maxHeartbeats 3000000 in
theorem pairNormal_analytic (q : ℝ × ℝ) : AnalyticAt ℝ pairNormal (centerR,q) := by
  apply ContDiffAt.analyticAt
  unfold pairNormal actualNumerator actualDelta
  dsimp only
  simp_rw [rawCurveRows]
  simp only [StructureCompetition.SevenMarks.Data.curve,rawData,axes,
    rowsVector,squareTest,sqRows,Rows.combine,polar,combined,mixedRows,
    rawPrefix,Prefix.u,Prefix.v,Prefix.h]
  norm_num
  fun_prop

def actualRatio (p : Raw45 × ℝ) : ℝ :=
  let c := (rawData p.1).curve
  left c.axes (c.atRow p.2) / (c.atRow p.2 0 * c.atRow p.2 1)

theorem ratio_center (i : Fin 7) : actualRatio (centerR,posR i) = (ratioVal (markRat i) : ℝ) := by
  unfold actualRatio
  dsimp only
  rw [base_eq,Example.axes_eq,Example.row_eq]
  fin_cases i <;> norm_num [posR,markRat,List.getD,left,D,ratioVal,pVal,aVal,cVal,discVal,eVal,Example.p,Example.A,Example.C₀,Example.E₀,Example.change]

theorem ratio_den_ne (i : Fin 7) :
    (rawData centerR).curve.atRow (posR i) 0 * (rawData centerR).curve.atRow (posR i) 1 ≠ 0 := by
  rw [base_eq,Example.row_eq]
  fin_cases i <;> norm_num [posR,markRat,List.getD,Example.p,Example.A]

set_option maxHeartbeats 3000000 in
theorem ratio_analytic (i : Fin 7) : AnalyticAt ℝ actualRatio (centerR,posR i) := by
  apply ContDiffAt.analyticAt
  unfold actualRatio
  dsimp only
  simp_rw [rawCurveRows]
  simp only [StructureCompetition.SevenMarks.Data.curve,rawData,axes,left,D,
    rowsVector,squareTest,sqRows,Rows.combine,polar,combined,mixedRows,
    rawPrefix,Prefix.u,Prefix.v,Prefix.h]
  norm_num
  fun_prop (disch := (fin_cases i <;> norm_num [posR,markRat,List.getD,centerR,baseQ]))

def movingNormal (u : Raw45 → ℝ) (x : Raw45) : ℝ :=
  pairNormal (x,u x,actualRatio (x,u x))
def fixedNormal (i : Fin 7) (x : Raw45) : ℝ :=
  pairNormal (x,posR i,(ratioVal (markRat i) : ℝ))

theorem movingNormal_analytic (i : Fin 7) (u : Raw45 → ℝ)
    (hu : AnalyticAt ℝ u centerR) (hu0 : u centerR = posR i) :
    AnalyticAt ℝ (movingNormal u) centerR := by
  have hpair : AnalyticAt ℝ (fun x : Raw45 => (x,u x)) centerR :=
    analyticAt_id.prod hu
  have hr : AnalyticAt ℝ (fun x : Raw45 => actualRatio (x,u x)) centerR := by
    have h := ratio_analytic i
    rw [← hu0] at h
    exact h.fun_comp (f := fun x : Raw45 => (x,u x)) hpair
  have h := pairNormal_analytic (posR i,(ratioVal (markRat i) : ℝ))
  have hc : (fun x : Raw45 => (x,u x,actualRatio (x,u x))) centerR =
      (centerR,posR i,(ratioVal (markRat i) : ℝ)) := by
    simp only [hu0,ratio_center i]
  rw [← hc] at h
  exact h.fun_comp (f := fun x : Raw45 => (x,u x,actualRatio (x,u x))) (analyticAt_id.prod (hu.prod hr))

theorem movingNormal_deriv (i : Fin 7) (u : Raw45 → ℝ)
    (hu : AnalyticAt ℝ u centerR) (hu0 : u centerR = posR i) :
    fderiv ℝ (movingNormal u) centerR = fderiv ℝ (fixedNormal i) centerR := by
  have hpair : AnalyticAt ℝ (fun x : Raw45 => (x,u x)) centerR :=
    analyticAt_id.prod hu
  have hr : AnalyticAt ℝ (fun x : Raw45 => actualRatio (x,u x)) centerR := by
    have h := ratio_analytic i
    rw [← hu0] at h
    exact h.fun_comp (f := fun x : Raw45 => (x,u x)) hpair
  apply moving_vector_deriv_eq_fixed (pairNormal_analytic _).differentiableAt
    (hu.prod hr).differentiableAt
  · simp only [hu0,ratio_center i]
  · exact pairNormal_flat

#print axioms movingNormal_deriv
#print axioms movingNormal_analytic
#print axioms moving_vector_deriv_eq_fixed
#print axioms pairNormal_flat
#print axioms pairNormal_analytic
#print axioms ratio_center
#print axioms ratio_analytic
end
end Chapter10.WeakJacobian.Paper
