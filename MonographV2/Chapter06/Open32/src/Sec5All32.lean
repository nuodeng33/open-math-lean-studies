import HorizontalCylinder
import TiltedClosure
import EndPath17
import EndPath18
import EndPath22
import EndPath23
import EndPath24
import EndPath25
import EndPath28
import EndPath29
import EndPath30
import EndPath31
import EndPath35
import EndPath36
import EndPath37
import EndPath38
import EndPath39
import EndPath40
import EndPath41
import EndPath42
import EndPath43
import EndPath44
import EndPath46
import EndTilt32
import EndTilt45
import EndTilt47
import EndTilt48
import EndTilt49
import EndTilt52
import EndTilt53
import EndTilt54
import EndTilt55
import EndTilt56
import EndTilt57
open MF25.DoubleOrbit.Chart Set Polynomial StructureCompetition.PencilSelection
open MF25.ChapterSix.HistoryJets
namespace MF25.ChapterSix.OpenRanks
noncomputable section
def horizontalExactDegrees : HLabel → Params → Prop
| .h17, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path17.p8 v).natDegree = 8 ∧
  (HistoryJets.Path17.p12 v).natDegree = 12 ∧
  (HistoryJets.Path17.p24 v).natDegree = 24 ∧
  (HistoryJets.Path17.p16 v).natDegree = 16 ∧
  (HistoryJets.Path17.p32 v).natDegree = 32 ∧
  (HistoryJets.Path17.p56 v).natDegree = 56 ∧
  (HistoryJets.Path17.output v).natDegree = 56
| .h18, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path18.p8 v).natDegree = 8 ∧
  (HistoryJets.Path18.p12 v).natDegree = 12 ∧
  (HistoryJets.Path18.p16 v).natDegree = 16 ∧
  (HistoryJets.Path18.p32 v).natDegree = 32 ∧
  (HistoryJets.Path18.p24 v).natDegree = 24 ∧
  (HistoryJets.Path18.p56 v).natDegree = 56 ∧
  (HistoryJets.Path18.output v).natDegree = 56
| .h22, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path22.p8 v).natDegree = 8 ∧
  (HistoryJets.Path22.p16 v).natDegree = 16 ∧
  (HistoryJets.Path22.p24 v).natDegree = 24 ∧
  (HistoryJets.Path22.p48 v).natDegree = 48 ∧
  (HistoryJets.Path22.p28 v).natDegree = 28 ∧
  (HistoryJets.Path22.p56 v).natDegree = 56 ∧
  (HistoryJets.Path22.output v).natDegree = 56
| .h23, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path23.p8 v).natDegree = 8 ∧
  (HistoryJets.Path23.p12 v).natDegree = 12 ∧
  (HistoryJets.Path23.p24 v).natDegree = 24 ∧
  (HistoryJets.Path23.p16 v).natDegree = 16 ∧
  (HistoryJets.Path23.p40 v).natDegree = 40 ∧
  (HistoryJets.Path23.p56 v).natDegree = 56 ∧
  (HistoryJets.Path23.output v).natDegree = 56
| .h24, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path24.p8 v).natDegree = 8 ∧
  (HistoryJets.Path24.p12 v).natDegree = 12 ∧
  (HistoryJets.Path24.p24 v).natDegree = 24 ∧
  (HistoryJets.Path24.p16 v).natDegree = 16 ∧
  (HistoryJets.Path24.p28 v).natDegree = 28 ∧
  (HistoryJets.Path24.p56 v).natDegree = 56 ∧
  (HistoryJets.Path24.output v).natDegree = 56
| .h25, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path25.p8 v).natDegree = 8 ∧
  (HistoryJets.Path25.p12 v).natDegree = 12 ∧
  (HistoryJets.Path25.p16 v).natDegree = 16 ∧
  (HistoryJets.Path25.p28 v).natDegree = 28 ∧
  (HistoryJets.Path25.p24 v).natDegree = 24 ∧
  (HistoryJets.Path25.p56 v).natDegree = 56 ∧
  (HistoryJets.Path25.output v).natDegree = 56
| .h28, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path28.p8 v).natDegree = 8 ∧
  (HistoryJets.Path28.p16 v).natDegree = 16 ∧
  (HistoryJets.Path28.p20 v).natDegree = 20 ∧
  (HistoryJets.Path28.p40 v).natDegree = 40 ∧
  (HistoryJets.Path28.p36 v).natDegree = 36 ∧
  (HistoryJets.Path28.p56 v).natDegree = 56 ∧
  (HistoryJets.Path28.output v).natDegree = 56
| .h29, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path29.p8 v).natDegree = 8 ∧
  (HistoryJets.Path29.p16 v).natDegree = 16 ∧
  (HistoryJets.Path29.p20 v).natDegree = 20 ∧
  (HistoryJets.Path29.p40 v).natDegree = 40 ∧
  (HistoryJets.Path29.p36 v).natDegree = 36 ∧
  (HistoryJets.Path29.p56 v).natDegree = 56 ∧
  (HistoryJets.Path29.output v).natDegree = 56
| .h30, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path30.p8 v).natDegree = 8 ∧
  (HistoryJets.Path30.p12 v).natDegree = 12 ∧
  (HistoryJets.Path30.p20 v).natDegree = 20 ∧
  (HistoryJets.Path30.p16 v).natDegree = 16 ∧
  (HistoryJets.Path30.p40 v).natDegree = 40 ∧
  (HistoryJets.Path30.p56 v).natDegree = 56 ∧
  (HistoryJets.Path30.output v).natDegree = 56
| .h31, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path31.p8 v).natDegree = 8 ∧
  (HistoryJets.Path31.p12 v).natDegree = 12 ∧
  (HistoryJets.Path31.p20 v).natDegree = 20 ∧
  (HistoryJets.Path31.p16 v).natDegree = 16 ∧
  (HistoryJets.Path31.p36 v).natDegree = 36 ∧
  (HistoryJets.Path31.p56 v).natDegree = 56 ∧
  (HistoryJets.Path31.output v).natDegree = 56
| .h35, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path35.p8 v).natDegree = 8 ∧
  (HistoryJets.Path35.p12 v).natDegree = 12 ∧
  (HistoryJets.Path35.p24 v).natDegree = 24 ∧
  (HistoryJets.Path35.p48 v).natDegree = 48 ∧
  (HistoryJets.Path35.p36 v).natDegree = 36 ∧
  (HistoryJets.Path35.p56 v).natDegree = 56 ∧
  (HistoryJets.Path35.output v).natDegree = 56
| .h36, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path36.p8 v).natDegree = 8 ∧
  (HistoryJets.Path36.p12 v).natDegree = 12 ∧
  (HistoryJets.Path36.p24 v).natDegree = 24 ∧
  (HistoryJets.Path36.p48 v).natDegree = 48 ∧
  (HistoryJets.Path36.p32 v).natDegree = 32 ∧
  (HistoryJets.Path36.p56 v).natDegree = 56 ∧
  (HistoryJets.Path36.output v).natDegree = 56
| .h37, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path37.p8 v).natDegree = 8 ∧
  (HistoryJets.Path37.p12 v).natDegree = 12 ∧
  (HistoryJets.Path37.p24 v).natDegree = 24 ∧
  (HistoryJets.Path37.p48 v).natDegree = 48 ∧
  (HistoryJets.Path37.p28 v).natDegree = 28 ∧
  (HistoryJets.Path37.p56 v).natDegree = 56 ∧
  (HistoryJets.Path37.output v).natDegree = 56
| .h38, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path38.p8 v).natDegree = 8 ∧
  (HistoryJets.Path38.p12 v).natDegree = 12 ∧
  (HistoryJets.Path38.p24 v).natDegree = 24 ∧
  (HistoryJets.Path38.p20 v).natDegree = 20 ∧
  (HistoryJets.Path38.p48 v).natDegree = 48 ∧
  (HistoryJets.Path38.p56 v).natDegree = 56 ∧
  (HistoryJets.Path38.output v).natDegree = 56
| .h39, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path39.p8 v).natDegree = 8 ∧
  (HistoryJets.Path39.p12 v).natDegree = 12 ∧
  (HistoryJets.Path39.p24 v).natDegree = 24 ∧
  (HistoryJets.Path39.p20 v).natDegree = 20 ∧
  (HistoryJets.Path39.p44 v).natDegree = 44 ∧
  (HistoryJets.Path39.p56 v).natDegree = 56 ∧
  (HistoryJets.Path39.output v).natDegree = 56
| .h40, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path40.p8 v).natDegree = 8 ∧
  (HistoryJets.Path40.p12 v).natDegree = 12 ∧
  (HistoryJets.Path40.p24 v).natDegree = 24 ∧
  (HistoryJets.Path40.p20 v).natDegree = 20 ∧
  (HistoryJets.Path40.p36 v).natDegree = 36 ∧
  (HistoryJets.Path40.p56 v).natDegree = 56 ∧
  (HistoryJets.Path40.output v).natDegree = 56
| .h41, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path41.p8 v).natDegree = 8 ∧
  (HistoryJets.Path41.p12 v).natDegree = 12 ∧
  (HistoryJets.Path41.p24 v).natDegree = 24 ∧
  (HistoryJets.Path41.p20 v).natDegree = 20 ∧
  (HistoryJets.Path41.p32 v).natDegree = 32 ∧
  (HistoryJets.Path41.p56 v).natDegree = 56 ∧
  (HistoryJets.Path41.output v).natDegree = 56
| .h42, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path42.p8 v).natDegree = 8 ∧
  (HistoryJets.Path42.p12 v).natDegree = 12 ∧
  (HistoryJets.Path42.p24 v).natDegree = 24 ∧
  (HistoryJets.Path42.p20 v).natDegree = 20 ∧
  (HistoryJets.Path42.p32 v).natDegree = 32 ∧
  (HistoryJets.Path42.p56 v).natDegree = 56 ∧
  (HistoryJets.Path42.output v).natDegree = 56
| .h43, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path43.p8 v).natDegree = 8 ∧
  (HistoryJets.Path43.p12 v).natDegree = 12 ∧
  (HistoryJets.Path43.p24 v).natDegree = 24 ∧
  (HistoryJets.Path43.p20 v).natDegree = 20 ∧
  (HistoryJets.Path43.p28 v).natDegree = 28 ∧
  (HistoryJets.Path43.p56 v).natDegree = 56 ∧
  (HistoryJets.Path43.output v).natDegree = 56
| .h44, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path44.p8 v).natDegree = 8 ∧
  (HistoryJets.Path44.p12 v).natDegree = 12 ∧
  (HistoryJets.Path44.p24 v).natDegree = 24 ∧
  (HistoryJets.Path44.p20 v).natDegree = 20 ∧
  (HistoryJets.Path44.p28 v).natDegree = 28 ∧
  (HistoryJets.Path44.p56 v).natDegree = 56 ∧
  (HistoryJets.Path44.output v).natDegree = 56
| .h46, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Path46.p8 v).natDegree = 8 ∧
  (HistoryJets.Path46.p12 v).natDegree = 12 ∧
  (HistoryJets.Path46.p20 v).natDegree = 20 ∧
  (HistoryJets.Path46.p40 v).natDegree = 40 ∧
  (HistoryJets.Path46.p28 v).natDegree = 28 ∧
  (HistoryJets.Path46.p56 v).natDegree = 56 ∧
  (HistoryJets.Path46.output v).natDegree = 56
theorem horizontal_exact_history_open (l : HLabel) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U,
      ∃ v : Params, horizontalExactDegrees l v ∧ coords 57 (horizontalOutput l v) = y ∧
        ∃ V, Program initial 8 V ∧ horizontalOutput l v ∈ V := by
  cases l with
  | h17 =>
    obtain ⟨U,ho,hn,h⟩ := Path17.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path17.param z,hz,he,hp⟩
  | h18 =>
    obtain ⟨U,ho,hn,h⟩ := Path18.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path18.param z,hz,he,hp⟩
  | h22 =>
    obtain ⟨U,ho,hn,h⟩ := Path22.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path22.param z,hz,he,hp⟩
  | h23 =>
    obtain ⟨U,ho,hn,h⟩ := Path23.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path23.param z,hz,he,hp⟩
  | h24 =>
    obtain ⟨U,ho,hn,h⟩ := Path24.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path24.param z,hz,he,hp⟩
  | h25 =>
    obtain ⟨U,ho,hn,h⟩ := Path25.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path25.param z,hz,he,hp⟩
  | h28 =>
    obtain ⟨U,ho,hn,h⟩ := Path28.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path28.param z,hz,he,hp⟩
  | h29 =>
    obtain ⟨U,ho,hn,h⟩ := Path29.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path29.param z,hz,he,hp⟩
  | h30 =>
    obtain ⟨U,ho,hn,h⟩ := Path30.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path30.param z,hz,he,hp⟩
  | h31 =>
    obtain ⟨U,ho,hn,h⟩ := Path31.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path31.param z,hz,he,hp⟩
  | h35 =>
    obtain ⟨U,ho,hn,h⟩ := Path35.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path35.param z,hz,he,hp⟩
  | h36 =>
    obtain ⟨U,ho,hn,h⟩ := Path36.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path36.param z,hz,he,hp⟩
  | h37 =>
    obtain ⟨U,ho,hn,h⟩ := Path37.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path37.param z,hz,he,hp⟩
  | h38 =>
    obtain ⟨U,ho,hn,h⟩ := Path38.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path38.param z,hz,he,hp⟩
  | h39 =>
    obtain ⟨U,ho,hn,h⟩ := Path39.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path39.param z,hz,he,hp⟩
  | h40 =>
    obtain ⟨U,ho,hn,h⟩ := Path40.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path40.param z,hz,he,hp⟩
  | h41 =>
    obtain ⟨U,ho,hn,h⟩ := Path41.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path41.param z,hz,he,hp⟩
  | h42 =>
    obtain ⟨U,ho,hn,h⟩ := Path42.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path42.param z,hz,he,hp⟩
  | h43 =>
    obtain ⟨U,ho,hn,h⟩ := Path43.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path43.param z,hz,he,hp⟩
  | h44 =>
    obtain ⟨U,ho,hn,h⟩ := Path44.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path44.param z,hz,he,hp⟩
  | h46 =>
    obtain ⟨U,ho,hn,h⟩ := Path46.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Path46.param z,hz,he,hp⟩
#print axioms horizontal_exact_history_open
def tiltedExactDegrees : TLabel → Params → Prop
| .t32, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Tilt32.p6 v).natDegree = 6 ∧
  (HistoryJets.Tilt32.p8 v).natDegree = 8 ∧
  (HistoryJets.Tilt32.p16 v).natDegree = 16 ∧
  (HistoryJets.Tilt32.p32 v).natDegree = 32 ∧
  (HistoryJets.Tilt32.p24 v).natDegree = 24 ∧
  (HistoryJets.Tilt32.p56 v).natDegree = 56 ∧
  (HistoryJets.Tilt32.output v).natDegree = 56
| .t45, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Tilt45.p8 v).natDegree = 8 ∧
  (HistoryJets.Tilt45.p12 v).natDegree = 12 ∧
  (HistoryJets.Tilt45.p24 v).natDegree = 24 ∧
  (HistoryJets.Tilt45.p14 v).natDegree = 14 ∧
  (HistoryJets.Tilt45.p28 v).natDegree = 28 ∧
  (HistoryJets.Tilt45.p56 v).natDegree = 56 ∧
  (HistoryJets.Tilt45.output v).natDegree = 56
| .t47, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Tilt47.p8 v).natDegree = 8 ∧
  (HistoryJets.Tilt47.p12 v).natDegree = 12 ∧
  (HistoryJets.Tilt47.p14 v).natDegree = 14 ∧
  (HistoryJets.Tilt47.p28 v).natDegree = 28 ∧
  (HistoryJets.Tilt47.p26 v).natDegree = 26 ∧
  (HistoryJets.Tilt47.p56 v).natDegree = 56 ∧
  (HistoryJets.Tilt47.output v).natDegree = 56
| .t48, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Tilt48.p8 v).natDegree = 8 ∧
  (HistoryJets.Tilt48.p10 v).natDegree = 10 ∧
  (HistoryJets.Tilt48.p14 v).natDegree = 14 ∧
  (HistoryJets.Tilt48.p28 v).natDegree = 28 ∧
  (HistoryJets.Tilt48.p24 v).natDegree = 24 ∧
  (HistoryJets.Tilt48.p56 v).natDegree = 56 ∧
  (HistoryJets.Tilt48.output v).natDegree = 56
| .t49, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Tilt49.p6 v).natDegree = 6 ∧
  (HistoryJets.Tilt49.p8 v).natDegree = 8 ∧
  (HistoryJets.Tilt49.p14 v).natDegree = 14 ∧
  (HistoryJets.Tilt49.p28 v).natDegree = 28 ∧
  (HistoryJets.Tilt49.p22 v).natDegree = 22 ∧
  (HistoryJets.Tilt49.p56 v).natDegree = 56 ∧
  (HistoryJets.Tilt49.output v).natDegree = 56
| .t52, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Tilt52.p6 v).natDegree = 6 ∧
  (HistoryJets.Tilt52.p10 v).natDegree = 10 ∧
  (HistoryJets.Tilt52.p20 v).natDegree = 20 ∧
  (HistoryJets.Tilt52.p16 v).natDegree = 16 ∧
  (HistoryJets.Tilt52.p40 v).natDegree = 40 ∧
  (HistoryJets.Tilt52.p56 v).natDegree = 56 ∧
  (HistoryJets.Tilt52.output v).natDegree = 56
| .t53, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Tilt53.p6 v).natDegree = 6 ∧
  (HistoryJets.Tilt53.p10 v).natDegree = 10 ∧
  (HistoryJets.Tilt53.p20 v).natDegree = 20 ∧
  (HistoryJets.Tilt53.p16 v).natDegree = 16 ∧
  (HistoryJets.Tilt53.p36 v).natDegree = 36 ∧
  (HistoryJets.Tilt53.p56 v).natDegree = 56 ∧
  (HistoryJets.Tilt53.output v).natDegree = 56
| .t54, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Tilt54.p6 v).natDegree = 6 ∧
  (HistoryJets.Tilt54.p10 v).natDegree = 10 ∧
  (HistoryJets.Tilt54.p14 v).natDegree = 14 ∧
  (HistoryJets.Tilt54.p28 v).natDegree = 28 ∧
  (HistoryJets.Tilt54.p24 v).natDegree = 24 ∧
  (HistoryJets.Tilt54.p56 v).natDegree = 56 ∧
  (HistoryJets.Tilt54.output v).natDegree = 56
| .t55, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Tilt55.p6 v).natDegree = 6 ∧
  (HistoryJets.Tilt55.p7 v).natDegree = 7 ∧
  (HistoryJets.Tilt55.p14 v).natDegree = 14 ∧
  (HistoryJets.Tilt55.p28 v).natDegree = 28 ∧
  (HistoryJets.Tilt55.p21 v).natDegree = 21 ∧
  (HistoryJets.Tilt55.p56 v).natDegree = 56 ∧
  (HistoryJets.Tilt55.output v).natDegree = 56
| .t56, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Tilt56.p5 v).natDegree = 5 ∧
  (HistoryJets.Tilt56.p10 v).natDegree = 10 ∧
  (HistoryJets.Tilt56.p14 v).natDegree = 14 ∧
  (HistoryJets.Tilt56.p28 v).natDegree = 28 ∧
  (HistoryJets.Tilt56.p24 v).natDegree = 24 ∧
  (HistoryJets.Tilt56.p56 v).natDegree = 56 ∧
  (HistoryJets.Tilt56.output v).natDegree = 56
| .t57, v =>
  (HistoryJets.quad v).natDegree = 2 ∧
  (HistoryJets.quart v).natDegree = 4 ∧
  (HistoryJets.Tilt57.p5 v).natDegree = 5 ∧
  (HistoryJets.Tilt57.p9 v).natDegree = 9 ∧
  (HistoryJets.Tilt57.p14 v).natDegree = 14 ∧
  (HistoryJets.Tilt57.p28 v).natDegree = 28 ∧
  (HistoryJets.Tilt57.p23 v).natDegree = 23 ∧
  (HistoryJets.Tilt57.p56 v).natDegree = 56 ∧
  (HistoryJets.Tilt57.output v).natDegree = 56
theorem tilted_exact_history_open (l : TLabel) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U,
      ∃ v : Params, tiltedExactDegrees l v ∧ coords 57 (tiltedOutput l v) = y ∧
        ∃ V, Program initial 8 V ∧ tiltedOutput l v ∈ V := by
  cases l with
  | t32 =>
    obtain ⟨U,ho,hn,h⟩ := Tilt32.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Tilt32.param z,hz,he,hp⟩
  | t45 =>
    obtain ⟨U,ho,hn,h⟩ := Tilt45.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Tilt45.param z,hz,he,hp⟩
  | t47 =>
    obtain ⟨U,ho,hn,h⟩ := Tilt47.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Tilt47.param z,hz,he,hp⟩
  | t48 =>
    obtain ⟨U,ho,hn,h⟩ := Tilt48.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Tilt48.param z,hz,he,hp⟩
  | t49 =>
    obtain ⟨U,ho,hn,h⟩ := Tilt49.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Tilt49.param z,hz,he,hp⟩
  | t52 =>
    obtain ⟨U,ho,hn,h⟩ := Tilt52.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Tilt52.param z,hz,he,hp⟩
  | t53 =>
    obtain ⟨U,ho,hn,h⟩ := Tilt53.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Tilt53.param z,hz,he,hp⟩
  | t54 =>
    obtain ⟨U,ho,hn,h⟩ := Tilt54.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Tilt54.param z,hz,he,hp⟩
  | t55 =>
    obtain ⟨U,ho,hn,h⟩ := Tilt55.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Tilt55.param z,hz,he,hp⟩
  | t56 =>
    obtain ⟨U,ho,hn,h⟩ := Tilt56.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Tilt56.param z,hz,he,hp⟩
  | t57 =>
    obtain ⟨U,ho,hn,h⟩ := Tilt57.guarded_physical_open
    refine ⟨U,ho,hn,?_⟩
    intro y hy
    obtain ⟨z,hz,he,hp⟩ := h y hy
    exact ⟨Tilt57.param z,hz,he,hp⟩
#print axioms tilted_exact_history_open
end
end MF25.ChapterSix.OpenRanks
