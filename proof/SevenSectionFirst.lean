module

public import SevenSectionLift
public import PertPrograms
public import StructureCompetition.SevenMarks.VerticalSharp

@[expose] public section

namespace Chapter10.WeakJacobian.Paper
open Filter Topology StructureCompetition.SevenMarks
open Chapter10.WeakJacobian.Paper.SquareChart
noncomputable section
set_option maxHeartbeats 2000000

theorem full_chart (i j : Fin 7) (hn : i ≠ j) :
    (Example.sample false).full (selected (Example.sample false) (posR i))
      (selected (Example.sample false) (posR j)) := by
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
  have ri : Example.R false (posR i) = 0 := by
    have r := rootResidual_zero i
    rw [rootResidual_base] at r
    linarith
  have rj : Example.R false (posR j) = 0 := by
    have r := rootResidual_zero j
    rw [rootResidual_base] at r
    linarith
  have gu : armGuard (rawData centerR) (u centerR) := by
    rw [hbu.start,base_eq]
    refine ⟨Example.h false,?_⟩
    rw [Example.row_eq]
    exact ⟨Example.pos _,mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (Example.guard _ _ ri)⟩
  have gv : armGuard (rawData centerR) (v centerR) := by
    rw [hbv.start,base_eq]
    refine ⟨Example.h false,?_⟩
    rw [Example.row_eq]
    exact ⟨Example.pos _,mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (Example.guard _ _ rj)⟩
  have hgd : DifferentiableAt ℝ g (rawData centerR).ordinary :=
    (hinv.self_of_nhds.1.fun_comp (f:=insertTarget) (insert_analytic _)).differentiableAt
  rw [← base_eq,← hbu.start,← hbv.start]
  refine full_from_graph centerR g u v hu.differentiableAt hv.differentiableAt gu gv hgd h0 ?_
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
end Chapter10.WeakJacobian.Paper
