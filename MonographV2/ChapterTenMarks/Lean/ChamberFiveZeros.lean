import FivePhysical
namespace Chapter10.WeakJacobian.Paper.Pert
open Matrix Filter Topology
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
noncomputable section
set_option linter.unusedSimpArgs false
def coeffFive (x : Raw45) : Fin 5 → ℝ :=
  ![(coeffExpr 0).eval x,(coeffExpr 1).eval x,(coeffExpr 3).eval x,
    (coeffExpr 4).eval x,(coeffExpr 5).eval x]

theorem leading_relation (x : Raw45) :
    (coeffExpr 2).eval x = x 12 * (coeffExpr 5).eval x := by
  norm_num [coeffExpr,ce,esub,Expr.eval,actual_numerator_expr,actual_delta_expr]
  simp only [actualNumerator,actualDelta]
  simp_rw [rawCurveRows]
  simp only [StructureCompetition.SevenMarks.Data.curve,rawData,axes,
    rawPrefix,Prefix.u,Prefix.v,Prefix.h,rowsVector,squareTest,sqRows,Rows.combine,polar,combined,mixedRows]
  norm_num
  ring

def incidenceRow (u : Raw45 → ℝ) (x : Raw45) : Fin 5 → ℝ :=
  let t := u x
  let z := actualRatio (x,t)
  ![1,t,-z,-z*t,(x 12-z)*t^2]

theorem moving_factor (u : Raw45 → ℝ) (x : Raw45) :
    movingNormal u x = ∑ j : Fin 5, incidenceRow u x j * coeffFive x j := by
  unfold movingNormal pairNormal
  change actualNumerator x (u x) - actualRatio (x,u x) * actualDelta x (u x) = _
  rw [actualNumerator_comb,actualDelta_comb]
  unfold comb
  dsimp only
  rw [leading_relation]
  simp [incidenceRow,coeffFive,comb,Fin.sum_univ_succ]
  ring

theorem coeffFive_zero : coeffFive baseR = 0 := by
  have hn (t : ℚ) : (numerator t).eval baseR = 0 := by
    rw [actual_numerator_expr]
    have f := pairNormal_flat ((t:ℝ),0)
    simpa [pairNormal] using f
  have hd (t : ℚ) : (delta t).eval baseR = 0 := by
    rw [actual_delta_expr]
    have f := pairNormal_flat ((t:ℝ),1)
    have g := pairNormal_flat ((t:ℝ),0)
    simp only [pairNormal,one_mul,zero_mul,sub_zero] at f g
    linarith
  funext i
  fin_cases i <;> norm_num [coeffFive,coeffExpr,ce,esub,Expr.eval,hn,hd]

theorem coeffFive_analytic (i : Fin 5) : AnalyticAt ℝ (fun x => coeffFive x i) baseR := by
  fin_cases i <;> simp only [coeffFive,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Fin.isValue] <;>
    exact Expr.analyticAt _ _

theorem incidenceRow_analytic (i : ℝ) (ri : Example.R true i=0) (u : Raw45 → ℝ)
    (hu : AnalyticAt ℝ u baseR) (h0 : u baseR = i) (k : Fin 5) :
    AnalyticAt ℝ (fun x => incidenceRow u x k) baseR := by
  have hpair : AnalyticAt ℝ (fun x : Raw45 => (x,u x)) baseR := analyticAt_id.prod hu
  have hr : AnalyticAt ℝ (fun x : Raw45 => actualRatio (x,u x)) baseR := by
    have h := ratio_analytic i ri
    rw [← h0] at h
    exact h.fun_comp (f:=fun x : Raw45 => (x,u x)) hpair
  have hv : AnalyticAt ℝ (fun x : Raw45 => x 12) baseR := by
    apply ContDiffAt.analyticAt
    fun_prop
  fin_cases k <;> simp only [incidenceRow,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Fin.isValue]
  · exact analyticAt_const
  · exact hu
  · exact hr.fun_neg
  · exact hr.fun_neg.fun_mul hu
  · exact (hv.fun_sub hr).fun_mul (hu.fun_pow 2)

theorem moving_deriv_factor (i : ℝ) (ri : Example.R true i=0) (u : Raw45 → ℝ)
    (hu : AnalyticAt ℝ u baseR) (h0 : u baseR = i) (w : Raw45) :
    fderiv ℝ (movingNormal u) baseR w =
      ∑ k : Fin 5, incidenceRow u baseR k * fderiv ℝ (fun x => coeffFive x k) baseR w := by
  have path : HasDerivAt (fun t : ℝ => baseR+t • w) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add baseR)
  have hpath : baseR+(0:ℝ) • w = baseR := by simp
  have hm : HasFDerivAt (movingNormal u) (fderiv ℝ (movingNormal u) baseR) (baseR+(0:ℝ) • w) := by
    rw [hpath]
    exact (movingNormal_analytic i ri u hu h0).differentiableAt.hasFDerivAt
  have hd := hm.comp_hasDerivAt 0 path
  have hk (k : Fin 5) :
      HasDerivAt (fun t : ℝ => coeffFive (baseR+t • w) k)
        (fderiv ℝ (fun x => coeffFive x k) baseR w) 0 := by
    have h : HasFDerivAt (fun x => coeffFive x k) (fderiv ℝ (fun x => coeffFive x k) baseR)
        (baseR+(0:ℝ) • w) := by
      rw [hpath]
      exact (coeffFive_analytic k).differentiableAt.hasFDerivAt
    exact h.comp_hasDerivAt 0 path
  have hj (k : Fin 5) :
      HasDerivAt (fun t : ℝ => incidenceRow u (baseR+t • w) k)
        (fderiv ℝ (fun x => incidenceRow u x k) baseR w) 0 := by
    have h : HasFDerivAt (fun x => incidenceRow u x k) (fderiv ℝ (fun x => incidenceRow u x k) baseR)
        (baseR+(0:ℝ) • w) := by
      rw [hpath]
      exact (incidenceRow_analytic i ri u hu h0 k).differentiableAt.hasFDerivAt
    exact h.comp_hasDerivAt 0 path
  have hp (k : Fin 5) : HasDerivAt (fun t : ℝ => incidenceRow u (baseR+t • w) k * coeffFive (baseR+t • w) k)
      (incidenceRow u baseR k * fderiv ℝ (fun x => coeffFive x k) baseR w) 0 := by
    simpa only [hpath,coeffFive_zero,Pi.zero_apply,mul_zero,zero_add] using (hj k).fun_mul (hk k)
  have hs := HasDerivAt.sum (u := Finset.univ) (fun k _ => hp k)
  have hm' : HasDerivAt (fun t : ℝ => movingNormal u (baseR + t • w))
    (fderiv ℝ (movingNormal u) baseR w) 0 := hd
  simp_rw [moving_factor] at hm'
  exact hm'.unique hs

def incidenceMatrix (u : Fin 7 → Raw45 → ℝ) (v : Fin 5 → Fin 7) (x : Raw45) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => incidenceRow (u (v i)) x j

theorem incidence_center_det (f : Fin 7 → ℝ) (hf : ∀ i, (Perturbed.Five.rootBox i).holds (f i))
    (hr : ∀ i, Example.R true (f i)=0) (u : Fin 7 → Raw45 → ℝ)
    (hu : ∀ i, AnalyticAt ℝ (u i) baseR) (h0 : ∀ i, u i baseR=f i)
    (v : Fin 5 → Fin 7) (hv : StrictMono v) :
    (incidenceMatrix u v baseR).det ≠ 0 := by
  have hh := five_moving_directions f hf hr u hu h0 v hv
  let C : Matrix (Fin 5) (Fin 5) ℝ := fun k j => fderiv ℝ (fun x => coeffFive x k) baseR (commonV j)
  have he : (fun i j : Fin 5 => fderiv ℝ (movingNormal (u (v i))) baseR (commonV j)) =
      incidenceMatrix u v baseR * C := by
    funext i j
    rw [moving_deriv_factor _ (hr _) _ (hu _) (h0 _),Matrix.mul_apply]
    rfl
  rw [he,Matrix.det_mul] at hh
  exact (mul_ne_zero_iff.mp hh).1

theorem five_zeros_eventually (f : Fin 7 → ℝ) (hf : ∀ i, (Perturbed.Five.rootBox i).holds (f i))
    (hr : ∀ i, Example.R true (f i)=0) (u : Fin 7 → Raw45 → ℝ)
    (hu : ∀ i, AnalyticAt ℝ (u i) baseR) (h0 : ∀ i, u i baseR=f i)
    (v : Fin 5 → Fin 7) (hv : StrictMono v) :
    ∀ᶠ x in 𝓝 baseR, (∀ i : Fin 5, movingNormal (u (v i)) x=0) →
      (∀ i : Fin 7, movingNormal (u i) x=0) := by
  have hcont : ContinuousAt (fun x => (incidenceMatrix u v x).det) baseR := by
    have hd : Continuous (fun A : Matrix (Fin 5) (Fin 5) ℝ => A.det) := Continuous.matrix_det continuous_id
    have hi : ContinuousAt (incidenceMatrix u v) baseR := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      (incidenceRow_analytic _ (hr _) _ (hu _) (h0 _) j).continuousAt
    exact ContinuousAt.comp (g:=fun A : Matrix (Fin 5) (Fin 5) ℝ => A.det) (f:=incidenceMatrix u v) hd.continuousAt hi
  have hne := hcont.eventually (isOpen_ne.mem_nhds (incidence_center_det f hf hr u hu h0 v hv))
  filter_upwards [hne] with x hx hz
  have he : incidenceMatrix u v x *ᵥ coeffFive x = 0 := by
    funext i
    change (∑ j, incidenceRow (u (v i)) x j * coeffFive x j) = 0
    rw [← moving_factor]
    exact hz i
  have hc : coeffFive x = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero hx
    rw [Matrix.mulVec_zero]
    exact he
  intro i
  rw [moving_factor,hc]
  simp

#print axioms five_zeros_eventually
#print axioms leading_relation
#print axioms moving_factor
#print axioms coeffFive_zero
#print axioms incidenceRow_analytic
end
end Chapter10.WeakJacobian.Paper.Pert
