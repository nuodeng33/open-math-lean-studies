import PivotKernel
import RankTilt49
open Set Filter Polynomial MF25.DoubleOrbit.Chart MF25.ChapterSix.HistoryJets
open scoped Topology
namespace MF25.ChapterSix.OpenRanks.Tilt49
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
def valid (z : E) : Prop :=
  (HistoryJets.quad (param z)).natDegree = 2 ∧
  (HistoryJets.quart (param z)).natDegree = 4 ∧
  (HistoryJets.Tilt49.p6 (param z)).natDegree = 6 ∧
  (HistoryJets.Tilt49.p8 (param z)).natDegree = 8 ∧
  (HistoryJets.Tilt49.p14 (param z)).natDegree = 14 ∧
  (HistoryJets.Tilt49.p28 (param z)).natDegree = 28 ∧
  (HistoryJets.Tilt49.p22 (param z)).natDegree = 22 ∧
  (HistoryJets.Tilt49.p56 (param z)).natDegree = 56 ∧
  (HistoryJets.Tilt49.output (param z)).natDegree = 56
theorem guard_quad : {z : E | (HistoryJets.quad (param z)).natDegree = 2} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_quad) (fun z x => bridge_quad x z) (fun z => quad_cap (param z))
  decide +kernel
theorem guard_quart : {z : E | (HistoryJets.quart (param z)).natDegree = 4} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_quart) (fun z x => bridge_quart x z) (fun z => (quart_jet (param z)).cap)
  decide +kernel
theorem guard_p6 : {z : E | (HistoryJets.Tilt49.p6 (param z)).natDegree = 6} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p6) (fun z x => bridge_p6 x z) (fun z => Tilt49.capp6 (param z))
  decide +kernel
theorem guard_p8 : {z : E | (HistoryJets.Tilt49.p8 (param z)).natDegree = 8} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p8) (fun z x => bridge_p8 x z) (fun z => Tilt49.capp8 (param z))
  decide +kernel
theorem guard_p14 : {z : E | (HistoryJets.Tilt49.p14 (param z)).natDegree = 14} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p14) (fun z x => bridge_p14 x z) (fun z => Tilt49.capp14 (param z))
  decide +kernel
theorem guard_p28 : {z : E | (HistoryJets.Tilt49.p28 (param z)).natDegree = 28} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p28) (fun z x => bridge_p28 x z) (fun z => Tilt49.capp28 (param z))
  decide +kernel
theorem guard_p22 : {z : E | (HistoryJets.Tilt49.p22 (param z)).natDegree = 22} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p22) (fun z x => bridge_p22 x z) (fun z => Tilt49.capp22 (param z))
  decide +kernel
theorem guard_p56 : {z : E | (HistoryJets.Tilt49.p56 (param z)).natDegree = 56} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p56) (fun z x => bridge_p56 x z) (fun z => Tilt49.capp56 (param z))
  decide +kernel
theorem guard_output : {z : E | (HistoryJets.Tilt49.output (param z)).natDegree = 56} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_output) (fun z x => bridge_output x z) (fun z => Tilt49.capoutput (param z))
  decide +kernel
theorem valid_near : {z : E | valid z} ∈ 𝓝 0 := by
  filter_upwards [guard_quad, guard_quart, guard_p6, guard_p8, guard_p14, guard_p28, guard_p22, guard_p56, guard_output] with z g0 g1 g2 g3 g4 g5 g6 g7 g8
  exact ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩
#print axioms valid_near
end MF25.ChapterSix.OpenRanks.Tilt49
