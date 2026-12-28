module

public import SevenSectionLift
public import PertPrograms
public import StructureCompetition.SevenMarks.VerticalSharp

@[expose] public section

namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology StructureCompetition.SevenMarks
open Chapter10.WeakJacobian.Paper.SquareChart
noncomputable section
set_option maxHeartbeats 2000000

theorem full_chart (i j : ℝ) (ri : Example.R true i=0) (rj : Example.R true j=0) (hn : i ≠ j) :
    (Example.sample true).full (selected (Example.sample true) i)
      (selected (Example.sample true) j) := by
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
  have gu : armGuard (rawData baseR) (u baseR) := by
    rw [hbu.start,actual_base]
    refine ⟨Example.h true,?_⟩
    rw [Example.row_eq]
    exact ⟨Example.pos _,mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (Example.guard _ _ ri)⟩
  have gv : armGuard (rawData baseR) (v baseR) := by
    rw [hbv.start,actual_base]
    refine ⟨Example.h true,?_⟩
    rw [Example.row_eq]
    exact ⟨Example.pos _,mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (Example.guard _ _ rj)⟩
  have hgd : DifferentiableAt ℝ g (rawData baseR).ordinary :=
    (hinv.self_of_nhds.1.fun_comp (f:=insertTarget) (insert_analytic _)).differentiableAt
  rw [← actual_base,← hbu.start,← hbv.start]
  refine full_from_graph baseR g u v hu.differentiableAt hv.differentiableAt gu gv hgd h0 ?_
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
  exact ⟨hgY,hmu hn1,hmv hn2,hvu⟩

#print axioms full_chart
end
end Chapter10.WeakJacobian.Paper.Pert
