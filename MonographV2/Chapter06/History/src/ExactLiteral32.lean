import DeclaredCharts
import ReverseFullConstrained17
import ReverseFullConstrained18
import ReverseFullConstrained22
import ReverseFullConstrained23
import ReverseFullConstrained24
import ReverseComplete25
import ReverseComplete28
import ReverseComplete29
import ReverseComplete30
import ReverseComplete31
import ReverseComplete32
import ReverseComplete35
import ReverseFullConstrained36
import ReverseFullConstrained37
import ReverseComplete38
import ReverseComplete39
import ReverseComplete40
import ReverseComplete41
import ReverseComplete42
import ReverseComplete43
import ReverseComplete44
import ReverseFullConstrained45
import ReverseFullConstrained46
import ReverseComplete47
import ReverseComplete48
import ReverseComplete49
import ReverseComplete52
import ReverseComplete53
import ReverseComplete54
import ReverseComplete55
import ReverseComplete56
import ReverseComplete57
namespace MF25.ChapterSix.PhysicalWord
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
open MF25.ChapterSix.RealHistory MF25.ChapterSix.HistoryJets MF25.ChapterSix.OpenRanks MF25.ChapterSix.UpperComplete MF25.DoubleOrbit.Chart
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
/-- Every actual realization of every one of the 32 chronological words uses
its named table chart at real parameter values, with all eight original strict
register guards and the original output-degree guard. Same polynomial, not
just the same top coefficient, generic subfamily or a point in the closure. -/
theorem all32_actual_to_named (i : ChartName) (x : VectorAt 56)
    (h : word56 (originalWord i) x) : namedTarget i x := by
  obtain ⟨hn,V,hh,hp⟩:=h
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (make_height x) hn
  rcases i with l|l
  · cases l with
    | h17 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path17.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h18 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path18.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h22 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path22.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h23 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path23.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h24 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path24.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h25 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path25.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h28 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path28.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h29 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path29.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h30 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path30.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h31 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path31.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h35 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path35.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h36 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path36.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h37 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path37.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h38 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path38.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h39 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path39.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h40 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path40.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h41 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path41.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h42 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path42.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h43 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path43.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h44 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path44.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | h46 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Path46.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
  · cases l with
    | t32 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Tilt32.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | t45 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Tilt45.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | t47 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Tilt47.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | t48 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Tilt48.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | t49 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Tilt49.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | t52 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Tilt52.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | t53 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Tilt53.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | t54 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Tilt54.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | t55 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Tilt55.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | t56 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Tilt56.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
    | t57 =>
      obtain ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8⟩ := Tilt57.any_realization_exact (p:=make x) hh hp
      exact ⟨v,he,d1,d2,d3,d4,d5,d6,d7,d8,(congrArg natDegree he).trans hd⟩
theorem actual_iff_original_chart (i : ChartName) (x : VectorAt 56) :
    word56 (originalWord i) x ↔ ∃ v, originalOutput i v=make x ∧ originalGuard i v :=
  signed_target_iff all32_actual_to_named i x
theorem density_iff_32_guarded_charts :
    Dense full56 ↔ ∀ x : VectorAt 56, ∃ i : ChartName, ∀ ε : ℝ, 0<ε →
      ∃ v : Params, originalGuard i v ∧ ∃ y, originalOutput i v=make y ∧ dist x y<ε :=
  density_of_literal_inverse all32_actual_to_named
#print axioms all32_actual_to_named
#print axioms actual_iff_original_chart
#print axioms density_iff_32_guarded_charts
end
end MF25.ChapterSix.PhysicalWord
