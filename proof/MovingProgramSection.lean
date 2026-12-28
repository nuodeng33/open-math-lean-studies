module

public import MovingStack

@[expose] public section
namespace Chapter10.WeakJacobian.Paper
open Filter Topology Module
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
open scoped ContDiff
noncomputable section
theorem inverse45 {f : Raw45 → Raw45}
    (ha : AnalyticAt ℝ f centerR) (inj : Function.Injective (fderiv ℝ f centerR)) :
    ∃ g : Raw45 → Raw45, g (f centerR) = centerR ∧
      ∀ᶠ y in 𝓝 (f centerR), AnalyticAt ℝ g y ∧ f (g y) = y := by
  let L := fderiv ℝ f centerR
  have hi : Function.Injective L.toLinearMap := inj
  have hb : Function.Bijective L.toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (rfl : finrank ℝ Raw45 = finrank ℝ Raw45)).mp hi⟩
  let e := (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv
  have he : fderiv ℝ f centerR = (e : Raw45 →L[ℝ] Raw45) := rfl
  have hf := ha.hasStrictFDerivAt
  rw [he] at hf
  let H := hf.toOpenPartialHomeomorph f
  have hg : AnalyticAt ℝ H.symm (f centerR) :=
    H.analyticAt_symm' hf.mem_toOpenPartialHomeomorph_source ha he
  exact ⟨H.symm,hf.localInverse_apply_image,
    hg.eventually_analyticAt.and hf.eventually_right_inverse⟩

theorem normal_marks (x : Raw45) (t : ℝ) (hp : 0 < (rawData x).curve.atRow t 0)
    (ha : (rawData x).curve.atRow t 1 ≠ 0) (hh : (rawData x).P.h ≠ 0)
    (hu : (rawData x).curve.axes.1 ≠ 0) (hr : rootResidual (x,t) = 0)
    (hn : pairNormal (x,t,actualRatio (x,t)) = 0) :
    some t ∈ (rawData x).positions := by
  let c := (rawData x).curve
  let r := c.atRow t
  change c.axes.1 ≠ 0 at hu
  have hd : c.axes.2.2 ≠ 0 := hh
  have hrow : r 0 * r 1 ≠ 0 := mul_ne_zero (ne_of_gt hp) ha
  change Ra c.axes r = 0 at hr
  change c.axes.2.1 * r 3 - c.axes.1 * r 4 -
    (left c.axes r / (r 0 * r 1)) * (c.axes.2.1 * r 1 - c.axes.1 * r 2) = 0 at hn
  have hmul : c.axes.2.1 * r 3 - c.axes.1 * r 4 =
      (left c.axes r * (c.axes.2.1 * r 1 - c.axes.1 * r 2)) / (r 0 * r 1) := by
    rw [← div_mul_eq_mul_div]
    exact sub_eq_zero.mp hn
  have hn' := (eq_div_iff hrow).mp hmul
  have hc : C₆ c.axes r = 0 := by
    unfold C₆ left right at *
    apply (mul_right_cancel₀ hu)
    linear_combination -hn'
  rw [(rawData x).position_eq hh]
  exact ⟨_,recover_left hd hp ha hr hc⟩

#print axioms inverse45
#print axioms normal_marks
end
end Chapter10.WeakJacobian.Paper

namespace Chapter10.WeakJacobian.Paper
open Filter Topology
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
noncomputable section
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2000000 in
theorem moving_row_cont (u : Raw45 → ℝ) (hu : ContinuousAt u centerR) (k : Fin 6) :
    ContinuousAt (fun x => (rawData x).curve.atRow (u x) k) centerR := by
  have hc : Continuous (fun z : Raw45 × ℝ => (rawData z.1).curve.atRow z.2 k) := by
    fin_cases k <;> simp_rw [rawCurveRows] <;>
      simp only [rowsVector,squareTest,sqRows,Rows.combine,polar,combined,mixedRows,
        rawPrefix,Prefix.u,Prefix.v,Prefix.h] <;> norm_num <;> fun_prop
  have hpair : ContinuousAt (fun x : Raw45 => (x,u x)) centerR := continuousAt_id.prodMk hu
  exact ContinuousAt.comp (g:=fun z : Raw45 × ℝ => (rawData z.1).curve.atRow z.2 k) (f:=fun x : Raw45 => (x,u x)) hc.continuousAt hpair

theorem moving_mark_eventually (i : Fin 7) (u : Raw45 → ℝ)
    (hu : StructureCompetition.Transition45.Branch rootResidual 0 centerR (posR i) u) :
    ∀ᶠ x in 𝓝 centerR, movingNormal u x = 0 → some (u x) ∈ (rawData x).positions := by
  have hp0 : 0 < (rawData centerR).curve.atRow (u centerR) 0 := by
    rw [hu.start,base_eq,Example.row_eq]
    fin_cases i <;> norm_num [posR,markRat,List.getD,Example.p]
  have ha0 : (rawData centerR).curve.atRow (u centerR) 1 ≠ 0 := by
    rw [hu.start,base_eq,Example.row_eq]
    fin_cases i <;> norm_num [posR,markRat,List.getD,Example.A]
  have hp := (moving_row_cont u hu.cont 0).eventually (Ioi_mem_nhds hp0)
  have ha := (moving_row_cont u hu.cont 1).eventually (isOpen_ne.mem_nhds ha0)
  have hh0 : (rawData centerR).P.h ≠ 0 := by rw [base_eq]; exact Example.h false
  have hu0 : (rawData centerR).curve.axes.1 ≠ 0 := by rw [base_eq,Example.axes_eq]; norm_num
  have hc : Continuous (fun x : Raw45 => (rawData x).P.h) := by
    simp only [rawData,rawPrefix,Prefix.h,Prefix.u,Prefix.v]
    fun_prop
  have hc' : Continuous (fun x : Raw45 => (rawData x).curve.axes.1) := by
    simp only [StructureCompetition.SevenMarks.Data.curve,rawData,rawPrefix,axes,Prefix.u]
    fun_prop
  have hh := hc.continuousAt.eventually (isOpen_ne.mem_nhds hh0)
  have hv := hc'.continuousAt.eventually (isOpen_ne.mem_nhds hu0)
  filter_upwards [hp,ha,hh,hv,hu.solves] with x p a h v r n
  exact normal_marks x (u x) p a h v r n

def insertTarget (y : Target) : Raw45 :=
  fun k => if h : k.val < 43 then y ⟨k.val,h⟩ else 0

theorem insert_analytic (y : Target) : AnalyticAt ℝ insertTarget y := by
  apply analyticAt_pi_iff.mpr
  intro k
  by_cases h : k.val < 43
  · simp only [insertTarget,h, dite_true]
    apply ContDiffAt.analyticAt
    fun_prop
  · simp [insertTarget,h,analyticAt_const]

theorem stack_center (u v : Raw45 → ℝ) :
    stackMoving u v centerR = insertTarget (rawData centerR).ordinary := by
  funext k
  by_cases h : k.val < 43
  · simp [stackMoving,insertTarget,h,Data.ordinary]
  · by_cases q : k.val = 43 <;> simp [stackMoving,insertTarget,h,q,movingNormal,pairNormal_flat]

theorem pos_injective : Function.Injective posR := by
  intro i j he
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [posR,markRat,List.getD] at he

set_option maxHeartbeats 2000000 in
theorem all_pairs_real_section (i j : Fin 7) (hn : i ≠ j) :
    ∃ g : Target → Raw45, ∃ u v : Raw45 → ℝ,
      g (rawData centerR).ordinary = centerR ∧
      u centerR = posR i ∧ v centerR = posR j ∧
      ∀ᶠ y in 𝓝 (rawData centerR).ordinary,
        AnalyticAt ℝ g y ∧
        (rawData (g y)).ordinary = y ∧
        some (u (g y)) ∈ (rawData (g y)).positions ∧
        some (v (g y)) ∈ (rawData (g y)).positions ∧
        u (g y) ≠ v (g y) ∧
        ∃ S, Program initial 7 S ∧ (rawData (g y)).Y ∈ S := by
  obtain ⟨u,hu,hbu⟩ := real_root_branch i
  obtain ⟨v,hv,hbv⟩ := real_root_branch j
  obtain ⟨f,hf,hfg⟩ := inverse45 (stackMoving_analytic i j u v hu hv hbu.start hbv.start)
    (stackMoving_injective i j hn u v hu hv hbu.start hbv.start)
  rw [stack_center] at hf hfg
  let g : Target → Raw45 := fun y => f (insertTarget y)
  have h0 : g (rawData centerR).ordinary = centerR := hf
  have him := (insert_analytic (rawData centerR).ordinary).continuousAt.tendsto
  have hinv := him.eventually hfg
  have hgc : ContinuousAt g (rawData centerR).ordinary :=
    hinv.self_of_nhds.1.continuousAt.comp (insert_analytic _).continuousAt
  have ht : Tendsto g (𝓝 (rawData centerR).ordinary) (𝓝 centerR) := by
    have hgt := hgc.tendsto
    rw [h0] at hgt
    exact hgt
  have hu_mark := ht.eventually (moving_mark_eventually i u hbu)
  have hv_mark := ht.eventually (moving_mark_eventually j v hbv)
  have hsep : u centerR ≠ v centerR := by
    rw [hbu.start,hbv.start]
    exact fun h => hn (pos_injective h)
  have he : ∀ᶠ x in 𝓝 centerR, u x ≠ v x := by
    have hne : u centerR - v centerR ≠ 0 := sub_ne_zero.mpr hsep
    have hv := (hbu.cont.sub hbv.cont).eventually (isOpen_ne.mem_nhds hne)
    filter_upwards [hv] with x hx
    exact sub_ne_zero.mp hx
  refine ⟨g,u,v,h0,hbu.start,hbv.start,?_⟩
  filter_upwards [hinv,hu_mark,hv_mark,ht.eventually he] with y hy hmu hmv hvu
  have hgY : (rawData (g y)).ordinary = y := by
    funext k
    have hx := congrFun hy.2 ⟨k.val,by omega⟩
    simpa [stackMoving,insertTarget,Data.ordinary,k.isLt] using hx
  have hn1 : movingNormal u (g y) = 0 := by
    have hx := congrFun hy.2 (43 : Fin 45)
    simpa [stackMoving,insertTarget] using hx
  have hn2 : movingNormal v (g y) = 0 := by
    have hx := congrFun hy.2 (44 : Fin 45)
    simpa [stackMoving,insertTarget] using hx
  have mark1 := hmu hn1
  have mark2 := hmv hn2
  exact ⟨hy.1.fun_comp (f:=insertTarget) (insert_analytic y),hgY,mark1,mark2,hvu,
    (rawData (g y)).genuine mark1 mark2 (fun h => hvu (Option.some.inj h))⟩

#print axioms all_pairs_real_section
end
end Chapter10.WeakJacobian.Paper
