import PivotKernel
import RankPath29
open Set Filter Polynomial MF25.DoubleOrbit.Chart MF25.ChapterSix.HistoryJets
open scoped Topology
namespace MF25.ChapterSix.OpenRanks.Path29
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
def valid (z : E) : Prop :=
  (HistoryJets.quad (param z)).natDegree = 2 ∧
  (HistoryJets.quart (param z)).natDegree = 4 ∧
  (HistoryJets.Path29.p8 (param z)).natDegree = 8 ∧
  (HistoryJets.Path29.p16 (param z)).natDegree = 16 ∧
  (HistoryJets.Path29.p20 (param z)).natDegree = 20 ∧
  (HistoryJets.Path29.p40 (param z)).natDegree = 40 ∧
  (HistoryJets.Path29.p36 (param z)).natDegree = 36 ∧
  (HistoryJets.Path29.p56 (param z)).natDegree = 56 ∧
  (HistoryJets.Path29.output (param z)).natDegree = 56
theorem guard_quad : {z : E | (HistoryJets.quad (param z)).natDegree = 2} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_quad) (fun z x => bridge_quad x z) (fun z => quad_cap (param z))
  decide +kernel
theorem guard_quart : {z : E | (HistoryJets.quart (param z)).natDegree = 4} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_quart) (fun z x => bridge_quart x z) (fun z => (quart_jet (param z)).cap)
  decide +kernel
theorem guard_p8 : {z : E | (HistoryJets.Path29.p8 (param z)).natDegree = 8} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p8) (fun z x => bridge_p8 x z) (fun z => (Path29.j8 (param z)).cap)
  decide +kernel
theorem guard_p16 : {z : E | (HistoryJets.Path29.p16 (param z)).natDegree = 16} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p16) (fun z x => bridge_p16 x z) (fun z => (Path29.j16 (param z)).cap)
  decide +kernel
theorem guard_p20 : {z : E | (HistoryJets.Path29.p20 (param z)).natDegree = 20} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p20) (fun z x => bridge_p20 x z) (fun z => (Path29.j20 (param z)).cap)
  decide +kernel
theorem guard_p40 : {z : E | (HistoryJets.Path29.p40 (param z)).natDegree = 40} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p40) (fun z x => bridge_p40 x z) (fun z => (Path29.j40 (param z)).cap)
  decide +kernel
theorem guard_p36 : {z : E | (HistoryJets.Path29.p36 (param z)).natDegree = 36} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p36) (fun z x => bridge_p36 x z) (fun z => (Path29.j36 (param z)).cap)
  decide +kernel
theorem guard_p56 : {z : E | (HistoryJets.Path29.p56 (param z)).natDegree = 56} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p56) (fun z x => bridge_p56 x z) (fun z => (Path29.j56 (param z)).cap)
  decide +kernel
theorem guard_output : {z : E | (HistoryJets.Path29.output (param z)).natDegree = 56} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_output) (fun z x => bridge_output x z) (fun z => Path29.capoutput (param z))
  decide +kernel
theorem valid_near : {z : E | valid z} ∈ 𝓝 0 := by
  filter_upwards [guard_quad, guard_quart, guard_p8, guard_p16, guard_p20, guard_p40, guard_p36, guard_p56, guard_output] with z g0 g1 g2 g3 g4 g5 g6 g7 g8
  exact ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩
#print axioms valid_near
end MF25.ChapterSix.OpenRanks.Path29
