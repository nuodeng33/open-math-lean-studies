module

public import PertActualRank
public import MovingStack
public import PertRegular

@[expose] public section
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
open scoped ContDiff
noncomputable section
set_option linter.unusedSimpArgs false
theorem pairNormal_flat (q : ℝ × ℝ) : pairNormal (baseR,q) = 0 := by
  unfold pairNormal actualNumerator actualDelta
  dsimp only
  rw [actual_base,Example.axes_eq,Example.row_eq]
  norm_num

set_option maxHeartbeats 3000000 in
theorem pairNormal_analytic (q : ℝ × ℝ) : AnalyticAt ℝ pairNormal (baseR,q) := by
  apply ContDiffAt.analyticAt
  unfold pairNormal actualNumerator actualDelta
  dsimp only
  simp_rw [rawCurveRows]
  simp only [StructureCompetition.SevenMarks.Data.curve,rawData,axes,
    rowsVector,squareTest,sqRows,Rows.combine,polar,combined,mixedRows,
    rawPrefix,Prefix.u,Prefix.v,Prefix.h]
  norm_num
  fun_prop

theorem ratio_center (i : ℝ) (ri : Example.R true i=0) :
    actualRatio (baseR,i) = Perturbed.Bridge.J i / Perturbed.Bridge.den i := by
  unfold actualRatio
  dsimp only
  rw [actual_base,Example.axes_eq,Example.row_eq]
  have hp := (Example.pos i).ne'
  have ha := Example.guard true i ri
  norm_num [left,D,Perturbed.Bridge.J,Perturbed.Bridge.den,Example.Δ]
  field_simp
  ring
theorem ratio_den_ne (i : ℝ) (ri : Example.R true i=0) :
    (rawData baseR).curve.atRow i 0 * (rawData baseR).curve.atRow i 1 ≠ 0 := by
  rw [actual_base,Example.row_eq]
  simpa using mul_ne_zero (Example.pos i).ne' (mul_ne_zero (by norm_num : (2:ℝ)≠0) (Example.guard true i ri))
theorem ratio_analytic (i : ℝ) (ri : Example.R true i=0) :
    AnalyticAt ℝ actualRatio (baseR,i) := by
  let c (z : Raw45 × ℝ) := (rawData z.1).curve
  let r (z : Raw45 × ℝ) := (c z).atRow z.2
  have den (k : Fin 6) : AnalyticAt ℝ (fun z => r z k) (baseR,i) := by
    apply ContDiffAt.analyticAt
    unfold r c
    simp_rw [rawCurveRows]
    fin_cases k <;> simp only [rowsVector,squareTest,sqRows,Rows.combine,polar,combined,mixedRows,
      rawPrefix,Prefix.u,Prefix.v,Prefix.h] <;> norm_num <;> fun_prop
  have num : AnalyticAt ℝ (fun z => left (c z).axes (r z)) (baseR,i) := by
    apply ContDiffAt.analyticAt
    unfold r c
    simp_rw [rawCurveRows]
    simp only [StructureCompetition.SevenMarks.Data.curve,rawData,axes,left,D,
      rowsVector,squareTest,sqRows,Rows.combine,polar,combined,mixedRows,
      rawPrefix,Prefix.u,Prefix.v,Prefix.h]
    norm_num
    fun_prop (disch := norm_num [baseR,baseQ,List.getD])
  exact num.fun_div ((den 0).fun_mul (den 1)) (ratio_den_ne i ri)
theorem movingNormal_analytic (i : ℝ) (ri : Example.R true i=0) (u : Raw45 → ℝ)
    (hu : AnalyticAt ℝ u baseR) (hu0 : u baseR = i) :
    AnalyticAt ℝ (movingNormal u) baseR := by
  have hpair : AnalyticAt ℝ (fun x : Raw45 => (x,u x)) baseR :=
    analyticAt_id.prod hu
  have hr : AnalyticAt ℝ (fun x : Raw45 => actualRatio (x,u x)) baseR := by
    have h := ratio_analytic i ri
    rw [← hu0] at h
    exact h.fun_comp (f := fun x : Raw45 => (x,u x)) hpair
  have h := pairNormal_analytic (i,(Perturbed.Bridge.J i/Perturbed.Bridge.den i))
  have hc : (fun x : Raw45 => (x,u x,actualRatio (x,u x))) baseR =
      (baseR,i,(Perturbed.Bridge.J i/Perturbed.Bridge.den i)) := by
    simp only [hu0,ratio_center i ri]
  rw [← hc] at h
  exact h.fun_comp (f := fun x : Raw45 => (x,u x,actualRatio (x,u x))) (analyticAt_id.prod (hu.prod hr))

set_option maxHeartbeats 1500000 in
theorem movingNormal_deriv (i : ℝ) (ri : Example.R true i=0) (u : Raw45 → ℝ)
    (hu : AnalyticAt ℝ u baseR) (hu0 : u baseR = i) :
    fderiv ℝ (movingNormal u) baseR = fderiv ℝ (response i) baseR := by
  have hpair : AnalyticAt ℝ (fun x : Raw45 => (x,u x)) baseR :=
    analyticAt_id.prod hu
  have hr : AnalyticAt ℝ (fun x : Raw45 => actualRatio (x,u x)) baseR := by
    have h := ratio_analytic i ri
    rw [← hu0] at h
    exact h.fun_comp (f := fun x : Raw45 => (x,u x)) hpair
  exact moving_vector_deriv_eq_fixed (p:=baseR) (a:=(i,Perturbed.Bridge.J i/Perturbed.Bridge.den i))
    (f:=pairNormal) (u:=fun x : Raw45 => (u x,actualRatio (x,u x)))
    (pairNormal_analytic _).differentiableAt (hu.prod hr).differentiableAt
    (by simp only [hu0,ratio_center i ri]) pairNormal_flat

#print axioms movingNormal_deriv
end
end Chapter10.WeakJacobian.Paper.Pert
