module

public import PertMovingRank
public import MovingProgramSection

@[expose] public section
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Module
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
noncomputable section
set_option linter.unusedSimpArgs false
theorem inverse45 {f : Raw45 → Raw45}
    (ha : AnalyticAt ℝ f baseR) (inj : Function.Injective (fderiv ℝ f baseR)) :
    ∃ g : Raw45 → Raw45, g (f baseR) = baseR ∧
      ∀ᶠ y in 𝓝 (f baseR), AnalyticAt ℝ g y ∧ f (g y) = y := by
  let L := fderiv ℝ f baseR
  have hi : Function.Injective L.toLinearMap := inj
  have hb : Function.Bijective L.toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (rfl : finrank ℝ Raw45 = finrank ℝ Raw45)).mp hi⟩
  let e := (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv
  have he : fderiv ℝ f baseR = (e : Raw45 →L[ℝ] Raw45) := rfl
  have hf := ha.hasStrictFDerivAt
  rw [he] at hf
  let H := hf.toOpenPartialHomeomorph f
  have hg : AnalyticAt ℝ H.symm (f baseR) :=
    H.analyticAt_symm' hf.mem_toOpenPartialHomeomorph_source ha he
  exact ⟨H.symm,hf.localInverse_apply_image,
    hg.eventually_analyticAt.and hf.eventually_right_inverse⟩

theorem moving_row_cont (u : Raw45 → ℝ) (hu : ContinuousAt u baseR) (k : Fin 6) :
    ContinuousAt (fun x => (rawData x).curve.atRow (u x) k) baseR := by
  have hc : Continuous (fun z : Raw45 × ℝ => (rawData z.1).curve.atRow z.2 k) := by
    fin_cases k <;> simp_rw [rawCurveRows] <;>
      simp only [rowsVector,squareTest,sqRows,Rows.combine,polar,combined,mixedRows,
        rawPrefix,Prefix.u,Prefix.v,Prefix.h] <;> norm_num <;> fun_prop
  have e : ContinuousAt (fun x : Raw45 => (x,u x)) baseR := continuousAt_id.prodMk hu
  exact ContinuousAt.comp (g:=fun z : Raw45 × ℝ => (rawData z.1).curve.atRow z.2 k) (f:=fun x : Raw45 => (x,u x)) hc.continuousAt e

set_option maxHeartbeats 1600000 in
theorem moving_mark_eventually (i : ℝ) (ri : Example.R true i=0) (u : Raw45 → ℝ)
    (hu : StructureCompetition.Transition45.Branch rootResidual 0 baseR i u) :
    ∀ᶠ x in 𝓝 baseR, movingNormal u x = 0 → some (u x) ∈ (rawData x).positions := by
  have hp0 : 0 < (rawData baseR).curve.atRow (u baseR) 0 := by
    rw [hu.start,actual_base,Example.row_eq]
    exact Example.pos i
  have ha0 : (rawData baseR).curve.atRow (u baseR) 1 ≠ 0 := by
    rw [hu.start,actual_base,Example.row_eq]
    exact mul_ne_zero (by norm_num : (2:ℝ)≠0) (Example.guard true i ri)
  have hp := (moving_row_cont u hu.cont 0).eventually (Ioi_mem_nhds hp0)
  have ha := (moving_row_cont u hu.cont 1).eventually (isOpen_ne.mem_nhds ha0)
  have hh0 : (rawData baseR).P.h ≠ 0 := by rw [actual_base]; exact Example.h true
  have hu0 : (rawData baseR).curve.axes.1 ≠ 0 := by rw [actual_base,Example.axes_eq]; norm_num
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
    stackMoving u v baseR = insertTarget (rawData baseR).ordinary := by
  funext k
  by_cases h : k.val < 43
  · simp [stackMoving,insertTarget,h,Data.ordinary]
  · by_cases q : k.val = 43 <;> simp [stackMoving,insertTarget,h,q,movingNormal,pairNormal_flat]

set_option maxHeartbeats 2000000 in
theorem all_pairs_real_section (i j : ℝ) (ri : Example.R true i=0) (rj : Example.R true j=0) (hn : i ≠ j) :
    ∃ g : Target → Raw45, ∃ u v : Raw45 → ℝ,
      g (rawData baseR).ordinary = baseR ∧
      u baseR = i ∧ v baseR = j ∧
      ∀ᶠ y in 𝓝 (rawData baseR).ordinary,
        AnalyticAt ℝ g y ∧
        (rawData (g y)).ordinary = y ∧
        some (u (g y)) ∈ (rawData (g y)).positions ∧
        some (v (g y)) ∈ (rawData (g y)).positions ∧
        u (g y) ≠ v (g y) ∧
        ∃ S, Program initial 7 S ∧ (rawData (g y)).Y ∈ S := by
  obtain ⟨u,hu,hbu⟩ := real_root_branch i ri
  obtain ⟨v,hv,hbv⟩ := real_root_branch j rj
  obtain ⟨f,hf,hfg⟩ := inverse45 (stackMoving_analytic i j ri rj u v hu hv hbu.start hbv.start)
    (stackMoving_injective i j ri rj hn u v hu hv hbu.start hbv.start)
  rw [stack_center] at hf hfg
  let g : Target → Raw45 := fun y => f (insertTarget y)
  have h0 : g (rawData baseR).ordinary = baseR := hf
  have him := (insert_analytic (rawData baseR).ordinary).continuousAt.tendsto
  have hinv := him.eventually hfg
  have hgc : ContinuousAt g (rawData baseR).ordinary :=
    hinv.self_of_nhds.1.continuousAt.comp (insert_analytic _).continuousAt
  have ht : Tendsto g (𝓝 (rawData baseR).ordinary) (𝓝 baseR) := by
    have hgt := hgc.tendsto
    rw [h0] at hgt
    exact hgt
  have hu_mark := ht.eventually (moving_mark_eventually i ri u hbu)
  have hv_mark := ht.eventually (moving_mark_eventually j rj v hbv)
  have hsep : u baseR ≠ v baseR := by
    rw [hbu.start,hbv.start]
    exact hn
  have he : ∀ᶠ x in 𝓝 baseR, u x ≠ v x :=
    (hbu.cont.ne_iff_eventually_ne hbv.cont).mp hsep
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
end Chapter10.WeakJacobian.Paper.Pert
