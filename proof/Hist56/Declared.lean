module
public import Hist56.WordExclusions
public import Hist56.PhysicalFlags
public import Hist56.Words0
public import Hist56.Words1
public import Hist56.Words2
public import Hist56.Words3
public import Hist56.Words4
public import Hist56.Words5
public import DoubleChartKernel

@[expose] public section

-- ExactClosures.lean
section
namespace MF25.ChapterSix.UpperComplete
open Set Polynomial StructureCompetition StructureCompetition.IsolatedGaps StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory
noncomputable section
/-- In a finite list, one fixed chronological word approximates a target at every precision:
this does not select a common word for all targets or bound its parameters. -/
theorem finite_exact_approximation {S : Finset GateWord} {x : VectorAt 56} :
    x∈closure (wordUnion56 S) ↔ ∃ l∈S, ∀ ε : ℝ, 0<ε → ∃ y, word56 l y ∧ dist x y<ε := by
  classical
  have he : wordUnion56 S = ⋃ l∈S, {y | word56 l y} := by ext y;simp [wordUnion56]
  rw [he,S.closure_biUnion]
  simp only [Set.mem_iUnion,exists_prop,Metric.mem_closure_iff,Set.mem_ofPred_eq]
theorem dense_iff_fixed_word_approximation (cert : Table56.sieve table60 8 []=true) :
    Dense full56 ↔ ∀ x : VectorAt 56, ∃ l∈listed32, ∀ ε : ℝ, 0<ε →
      ∃ y, word56 l y ∧ dist x y<ε := by
  rw [original_density_iff_words cert]
  exact forall_congr' fun _ => finite_exact_approximation
#print axioms dense_iff_fixed_word_approximation
end
end MF25.ChapterSix.UpperComplete
end

-- PhysicalReduction.lean
section

namespace MF25.ChapterSix.OriginalEndpoint
open StructureCompetition.IsolatedGaps
open MF25.ChapterSix.RealHistory MF25.ChapterSix.UpperComplete

theorem exact_target_reduction :
    Dense full56 ↔ ∀ x : VectorAt 56, ∃ l ∈ listed32, ∀ ε : ℝ, 0 < ε →
      ∃ y, word56 l y ∧ dist x y < ε :=
  dense_iff_fixed_word_approximation verified_table

#print axioms exact_target_reduction
end MF25.ChapterSix.OriginalEndpoint
end

-- DeclaredCharts.lean
section
namespace MF25.ChapterSix.OpenRanks
open MF25.DoubleOrbit.Chart MF25.ChapterSix.HistoryJets Polynomial
noncomputable section
def horizontalDegrees : HLabel → Params → Prop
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
def tiltedDegrees : TLabel → Params → Prop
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
end
end MF25.ChapterSix.OpenRanks

namespace MF25.ChapterSix.PhysicalWord
open Set Polynomial StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
open MF25.DoubleOrbit.Chart MF25.ChapterSix.RealHistory MF25.ChapterSix.HistoryJets
open MF25.ChapterSix.OpenRanks MF25.ChapterSix.UpperComplete
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3200000

def horizontalWord : HLabel→GateWord
  | .h17 => Path17.strictWord
  | .h18 => Path18.strictWord
  | .h22 => Path22.strictWord
  | .h23 => Path23.strictWord
  | .h24 => Path24.strictWord
  | .h25 => Path25.strictWord
  | .h28 => Path28.strictWord
  | .h29 => Path29.strictWord
  | .h30 => Path30.strictWord
  | .h31 => Path31.strictWord
  | .h35 => Path35.strictWord
  | .h36 => Path36.strictWord
  | .h37 => Path37.strictWord
  | .h38 => Path38.strictWord
  | .h39 => Path39.strictWord
  | .h40 => Path40.strictWord
  | .h41 => Path41.strictWord
  | .h42 => Path42.strictWord
  | .h43 => Path43.strictWord
  | .h44 => Path44.strictWord
  | .h46 => Path46.strictWord
theorem horizontal_realizes (l:HLabel) (v:Params) (h:horizontalDegrees l v) :
  (horizontalOutput l v).natDegree=56 ∧ ∃ V,GateHistory (horizontalWord l) V ∧ horizontalOutput l v∈V := by
  cases l with
  | h17 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path17.exact_gate_history v a b c d e f g h'⟩
  | h18 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path18.exact_gate_history v a b c d e f g h'⟩
  | h22 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path22.exact_gate_history v a b c d e f g h'⟩
  | h23 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path23.exact_gate_history v a b c d e f g h'⟩
  | h24 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path24.exact_gate_history v a b c d e f g h'⟩
  | h25 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path25.exact_gate_history v a b c d e f g h'⟩
  | h28 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path28.exact_gate_history v a b c d e f g h'⟩
  | h29 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path29.exact_gate_history v a b c d e f g h'⟩
  | h30 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path30.exact_gate_history v a b c d e f g h'⟩
  | h31 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path31.exact_gate_history v a b c d e f g h'⟩
  | h35 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path35.exact_gate_history v a b c d e f g h'⟩
  | h36 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path36.exact_gate_history v a b c d e f g h'⟩
  | h37 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path37.exact_gate_history v a b c d e f g h'⟩
  | h38 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path38.exact_gate_history v a b c d e f g h'⟩
  | h39 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path39.exact_gate_history v a b c d e f g h'⟩
  | h40 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path40.exact_gate_history v a b c d e f g h'⟩
  | h41 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path41.exact_gate_history v a b c d e f g h'⟩
  | h42 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path42.exact_gate_history v a b c d e f g h'⟩
  | h43 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path43.exact_gate_history v a b c d e f g h'⟩
  | h44 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path44.exact_gate_history v a b c d e f g h'⟩
  | h46 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Path46.exact_gate_history v a b c d e f g h'⟩
def tiltedWord : TLabel→GateWord
  | .t32 => Tilt32.strictWord
  | .t45 => Tilt45.strictWord
  | .t47 => Tilt47.strictWord
  | .t48 => Tilt48.strictWord
  | .t49 => Tilt49.strictWord
  | .t52 => Tilt52.strictWord
  | .t53 => Tilt53.strictWord
  | .t54 => Tilt54.strictWord
  | .t55 => Tilt55.strictWord
  | .t56 => Tilt56.strictWord
  | .t57 => Tilt57.strictWord
theorem tilted_realizes (l:TLabel) (v:Params) (h:tiltedDegrees l v) :
  (tiltedOutput l v).natDegree=56 ∧ ∃ V,GateHistory (tiltedWord l) V ∧ tiltedOutput l v∈V := by
  cases l with
  | t32 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt32.exact_gate_history v a b c d e f g h'⟩
  | t45 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt45.exact_gate_history v a b c d e f g h'⟩
  | t47 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt47.exact_gate_history v a b c d e f g h'⟩
  | t48 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt48.exact_gate_history v a b c d e f g h'⟩
  | t49 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt49.exact_gate_history v a b c d e f g h'⟩
  | t52 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt52.exact_gate_history v a b c d e f g h'⟩
  | t53 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt53.exact_gate_history v a b c d e f g h'⟩
  | t54 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt54.exact_gate_history v a b c d e f g h'⟩
  | t55 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt55.exact_gate_history v a b c d e f g h'⟩
  | t56 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt56.exact_gate_history v a b c d e f g h'⟩
  | t57 =>
    obtain ⟨a,b,c,d,e,f,g,h',o⟩:=h
    exact ⟨o,Tilt57.exact_gate_history v a b c d e f g h'⟩
def chartWords : Finset GateWord := {Path17.strictWord,Path18.strictWord,Path22.strictWord,Path23.strictWord,Path24.strictWord,Path25.strictWord,Path28.strictWord,Path29.strictWord,Path30.strictWord,Path31.strictWord,Path35.strictWord,Path36.strictWord,Path37.strictWord,Path38.strictWord,Path39.strictWord,Path40.strictWord,Path41.strictWord,Path42.strictWord,Path43.strictWord,Path44.strictWord,Path46.strictWord,Tilt32.strictWord,Tilt45.strictWord,Tilt47.strictWord,Tilt48.strictWord,Tilt49.strictWord,Tilt52.strictWord,Tilt53.strictWord,Tilt54.strictWord,Tilt55.strictWord,Tilt56.strictWord,Tilt57.strictWord}
/-- Literal comparison of the 21+11 concrete certificate rows and the original restored table. -/
theorem charts_table : chartWords = listed32 := by decide +kernel


abbrev ChartName := HLabel ⊕ TLabel

def originalWord : ChartName → GateWord
  | .inl i => horizontalWord i
  | .inr i => tiltedWord i

def originalGuard : ChartName → Params → Prop
  | .inl i => horizontalDegrees i
  | .inr i => tiltedDegrees i

def originalOutput : ChartName → Params → Pol
  | .inl i => horizontalOutput i
  | .inr i => tiltedOutput i

def namedTarget (i : ChartName) (x : VectorAt 56) :=
  ∃ v : Params, originalOutput i v = make x ∧ originalGuard i v

theorem in_table (i : ChartName) : originalWord i ∈ listed32 := by
  rcases i with l|l <;> cases l <;> decide +kernel

theorem has_name {l : GateWord} (h : l ∈ listed32) : ∃ i : ChartName, originalWord i = l := by
  rw [← charts_table] at h
  simp only [chartWords, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨.inl .h17, rfl⟩
  · exact ⟨.inl .h18, rfl⟩
  · exact ⟨.inl .h22, rfl⟩
  · exact ⟨.inl .h23, rfl⟩
  · exact ⟨.inl .h24, rfl⟩
  · exact ⟨.inl .h25, rfl⟩
  · exact ⟨.inl .h28, rfl⟩
  · exact ⟨.inl .h29, rfl⟩
  · exact ⟨.inl .h30, rfl⟩
  · exact ⟨.inl .h31, rfl⟩
  · exact ⟨.inl .h35, rfl⟩
  · exact ⟨.inl .h36, rfl⟩
  · exact ⟨.inl .h37, rfl⟩
  · exact ⟨.inl .h38, rfl⟩
  · exact ⟨.inl .h39, rfl⟩
  · exact ⟨.inl .h40, rfl⟩
  · exact ⟨.inl .h41, rfl⟩
  · exact ⟨.inl .h42, rfl⟩
  · exact ⟨.inl .h43, rfl⟩
  · exact ⟨.inl .h44, rfl⟩
  · exact ⟨.inl .h46, rfl⟩
  · exact ⟨.inr .t32, rfl⟩
  · exact ⟨.inr .t45, rfl⟩
  · exact ⟨.inr .t47, rfl⟩
  · exact ⟨.inr .t48, rfl⟩
  · exact ⟨.inr .t49, rfl⟩
  · exact ⟨.inr .t52, rfl⟩
  · exact ⟨.inr .t53, rfl⟩
  · exact ⟨.inr .t54, rfl⟩
  · exact ⟨.inr .t55, rfl⟩
  · exact ⟨.inr .t56, rfl⟩
  · exact ⟨.inr .t57, rfl⟩

private theorem guard_exact (i : ChartName) (v : Params) (h : originalGuard i v) :
    (originalOutput i v).natDegree = 56 ∧
      ∃ V, GateHistory (originalWord i) V ∧ originalOutput i v ∈ V := by
  rcases i with l|l
  · exact horizontal_realizes l v h
  · exact tilted_realizes l v h

theorem target_to_word (i : ChartName) (x : VectorAt 56) (h : namedTarget i x) :
    word56 (originalWord i) x := by
  obtain ⟨v, hv, hg⟩ := h
  obtain ⟨deg, V, hist, hit⟩ := guard_exact i v hg
  rw [hv] at hit deg
  have ne : make x ≠ 0 := by intro h; rw [h, natDegree_zero] at deg; omega
  exact ⟨by have ht := leadingCoeff_ne_zero.mpr ne; rw [← coeff_natDegree, deg] at ht; exact ht, V, hist, hit⟩

theorem signed_target_iff
    (inverse : ∀ i x, word56 (originalWord i) x → namedTarget i x)
    (i : ChartName) (x : VectorAt 56) :
    word56 (originalWord i) x ↔ namedTarget i x :=
  ⟨inverse i x, target_to_word i x⟩

theorem density_of_literal_inverse
    (inverse : ∀ i x, word56 (originalWord i) x → namedTarget i x) :
    Dense full56 ↔ ∀ x : VectorAt 56, ∃ i : ChartName, ∀ ε : ℝ, 0 < ε →
      ∃ v : Params, originalGuard i v ∧ ∃ y, originalOutput i v = make y ∧ dist x y < ε := by
  rw [OriginalEndpoint.exact_target_reduction]
  constructor
  · intro h x
    obtain ⟨l, hl, approx⟩ := h x
    obtain ⟨i, rfl⟩ := has_name hl
    refine ⟨i, ?_⟩
    intro ε he
    obtain ⟨y, hy, hxy⟩ := approx ε he
    obtain ⟨v, hv, hg⟩ := inverse i y hy
    exact ⟨v, hg, y, hv, hxy⟩
  · intro h x
    obtain ⟨i, hi⟩ := h x
    refine ⟨originalWord i, in_table i, ?_⟩
    intro ε he
    obtain ⟨v, hg, y, hv, hxy⟩ := hi ε he
    exact ⟨y, target_to_word i y ⟨v, hv, hg⟩, hxy⟩

#print axioms in_table
#print axioms has_name
#print axioms target_to_word
#print axioms density_of_literal_inverse
end
end MF25.ChapterSix.PhysicalWord
end
