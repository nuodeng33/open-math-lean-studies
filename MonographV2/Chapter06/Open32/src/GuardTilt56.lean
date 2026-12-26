import PivotKernel
import RankTilt56
open Set Filter Polynomial MF25.DoubleOrbit.Chart MF25.ChapterSix.HistoryJets
open scoped Topology
namespace MF25.ChapterSix.OpenRanks.Tilt56
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
def valid (z : E) : Prop :=
  (HistoryJets.quad (param z)).natDegree = 2 ∧
  (HistoryJets.quart (param z)).natDegree = 4 ∧
  (HistoryJets.Tilt56.p5 (param z)).natDegree = 5 ∧
  (HistoryJets.Tilt56.p10 (param z)).natDegree = 10 ∧
  (HistoryJets.Tilt56.p14 (param z)).natDegree = 14 ∧
  (HistoryJets.Tilt56.p28 (param z)).natDegree = 28 ∧
  (HistoryJets.Tilt56.p24 (param z)).natDegree = 24 ∧
  (HistoryJets.Tilt56.p56 (param z)).natDegree = 56 ∧
  (HistoryJets.Tilt56.output (param z)).natDegree = 56
theorem guard_quad : {z : E | (HistoryJets.quad (param z)).natDegree = 2} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_quad) (fun z x => bridge_quad x z) (fun z => quad_cap (param z))
  decide +kernel
theorem guard_quart : {z : E | (HistoryJets.quart (param z)).natDegree = 4} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_quart) (fun z x => bridge_quart x z) (fun z => (quart_jet (param z)).cap)
  decide +kernel
theorem guard_p5 : {z : E | (HistoryJets.Tilt56.p5 (param z)).natDegree = 5} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p5) (fun z x => bridge_p5 x z) (fun z => Tilt56.capp5 (param z))
  decide +kernel
theorem guard_p10 : {z : E | (HistoryJets.Tilt56.p10 (param z)).natDegree = 10} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p10) (fun z x => bridge_p10 x z) (fun z => Tilt56.capp10 (param z))
  decide +kernel
theorem guard_p14 : {z : E | (HistoryJets.Tilt56.p14 (param z)).natDegree = 14} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p14) (fun z x => bridge_p14 x z) (fun z => Tilt56.capp14 (param z))
  decide +kernel
theorem guard_p28 : {z : E | (HistoryJets.Tilt56.p28 (param z)).natDegree = 28} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p28) (fun z x => bridge_p28 x z) (fun z => Tilt56.capp28 (param z))
  decide +kernel
theorem guard_p24 : {z : E | (HistoryJets.Tilt56.p24 (param z)).natDegree = 24} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p24) (fun z x => bridge_p24 x z) (fun z => Tilt56.capp24 (param z))
  decide +kernel
theorem guard_p56 : {z : E | (HistoryJets.Tilt56.p56 (param z)).natDegree = 56} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p56) (fun z x => bridge_p56 x z) (fun z => Tilt56.capp56 (param z))
  decide +kernel
theorem guard_output : {z : E | (HistoryJets.Tilt56.output (param z)).natDegree = 56} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_output) (fun z x => bridge_output x z) (fun z => Tilt56.capoutput (param z))
  decide +kernel
theorem valid_near : {z : E | valid z} ∈ 𝓝 0 := by
  filter_upwards [guard_quad, guard_quart, guard_p5, guard_p10, guard_p14, guard_p28, guard_p24, guard_p56, guard_output] with z g0 g1 g2 g3 g4 g5 g6 g7 g8
  exact ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩
#print axioms valid_near
end MF25.ChapterSix.OpenRanks.Tilt56
