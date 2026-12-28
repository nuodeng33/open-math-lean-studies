module

public import ARealIndexLocal.FiniteStationary

@[expose] public section
namespace MultiplicationBudget.AResultant.Regular
open AQuadric AQuadricParam AResultant.Generic AQuadricTransfer
open MultiplicationBudget.ARealIndexLocal
noncomputable section

theorem actualFullOpen_real_chart (d : Input ℝ) (hop : specialize d actualFullOpen ≠ 0)
    (x : Point ℝ) (hs : d.system x) : d.General ∧ d.conic x.l ≠ 0 ∧ x.u ≠ 0 := by
  have hG := (actual_principal_conditions d _ hop).1
  let φ := algebraMap ℝ ℂ
  let e := mapInput φ d
  have heop : specialize e actualFullOpen≠0 := principal_nonzero_mapInput φ d actualFullOpen hop
  obtain ⟨hE,he,_,_,_⟩ := actual_principal_conditions e _ heop
  rw [map_axisGoodProduct,mapPencil_specialize] at he
  obtain ⟨hU,hW⟩ := axis_conditions_of_good _ (e.pencil_bounds hE.t) he
  have heS : e.system (realPointMap x) := realSystem_map d hG.k x hs
  have hec : e.conic (realPointMap x).l ≠ 0 :=
    e.system_open_of_axis_coprime hE.k (mul_ne_zero hE.k hE.axis) hU hW _ heS
  have hmap : e.conic (realPointMap x).l = φ (d.conic x.l) := by
    simp [e,φ,mapInput,realPointMap,Input.conic,Input.middle,Input.offset,Input.T,Input.B,Input.M,Input.A]
  have hc : d.conic x.l≠0 := by intro hh; exact hec (by rw [hmap,hh,map_zero])
  exact ⟨hG,hc,d.system_u_ne_zero hG.k x hs hc⟩
end
end MultiplicationBudget.AResultant.Regular
