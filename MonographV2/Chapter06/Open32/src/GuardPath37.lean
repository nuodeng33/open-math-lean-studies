import PivotKernel
import RankPath37
open Set Filter Polynomial MF25.DoubleOrbit.Chart MF25.ChapterSix.HistoryJets
open scoped Topology
namespace MF25.ChapterSix.OpenRanks.Path37
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
def valid (z : E) : Prop :=
  (HistoryJets.quad (param z)).natDegree = 2 ∧
  (HistoryJets.quart (param z)).natDegree = 4 ∧
  (HistoryJets.Path37.p8 (param z)).natDegree = 8 ∧
  (HistoryJets.Path37.p12 (param z)).natDegree = 12 ∧
  (HistoryJets.Path37.p24 (param z)).natDegree = 24 ∧
  (HistoryJets.Path37.p48 (param z)).natDegree = 48 ∧
  (HistoryJets.Path37.p28 (param z)).natDegree = 28 ∧
  (HistoryJets.Path37.p56 (param z)).natDegree = 56 ∧
  (HistoryJets.Path37.output (param z)).natDegree = 56
theorem guard_quad : {z : E | (HistoryJets.quad (param z)).natDegree = 2} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_quad) (fun z x => bridge_quad x z) (fun z => quad_cap (param z))
  decide +kernel
theorem guard_quart : {z : E | (HistoryJets.quart (param z)).natDegree = 4} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_quart) (fun z x => bridge_quart x z) (fun z => (quart_jet (param z)).cap)
  decide +kernel
theorem guard_p8 : {z : E | (HistoryJets.Path37.p8 (param z)).natDegree = 8} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p8) (fun z x => bridge_p8 x z) (fun z => (Path37.j8 (param z)).cap)
  decide +kernel
theorem guard_p12 : {z : E | (HistoryJets.Path37.p12 (param z)).natDegree = 12} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p12) (fun z x => bridge_p12 x z) (fun z => (Path37.j12 (param z)).cap)
  decide +kernel
theorem guard_p24 : {z : E | (HistoryJets.Path37.p24 (param z)).natDegree = 24} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p24) (fun z x => bridge_p24 x z) (fun z => (Path37.j24 (param z)).cap)
  decide +kernel
theorem guard_p48 : {z : E | (HistoryJets.Path37.p48 (param z)).natDegree = 48} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p48) (fun z x => bridge_p48 x z) (fun z => (Path37.j48 (param z)).cap)
  decide +kernel
theorem guard_p28 : {z : E | (HistoryJets.Path37.p28 (param z)).natDegree = 28} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p28) (fun z x => bridge_p28 x z) (fun z => (Path37.j28 (param z)).cap)
  decide +kernel
theorem guard_p56 : {z : E | (HistoryJets.Path37.p56 (param z)).natDegree = 56} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_p56) (fun z x => bridge_p56 x z) (fun z => (Path37.j56 (param z)).cap)
  decide +kernel
theorem guard_output : {z : E | (HistoryJets.Path37.output (param z)).natDegree = 56} ∈ 𝓝 0 := by
  apply guard_nhds (e:=t_output) (fun z x => bridge_output x z) (fun z => Path37.capoutput (param z))
  decide +kernel
theorem valid_near : {z : E | valid z} ∈ 𝓝 0 := by
  filter_upwards [guard_quad, guard_quart, guard_p8, guard_p12, guard_p24, guard_p48, guard_p28, guard_p56, guard_output] with z g0 g1 g2 g3 g4 g5 g6 g7 g8
  exact ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩
#print axioms valid_near
end MF25.ChapterSix.OpenRanks.Path37
