module
public import Hist56.Exact
public import Hist56.CanonicalSlots

@[expose] public section

-- CanonicalLiteral32.lean
section
namespace MF25.ChapterSix.PhysicalWord
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps
open MF25.ChapterSix.RealHistory MF25.ChapterSix.HistoryJets MF25.ChapterSix.OpenRanks MF25.ChapterSix.UpperComplete MF25.DoubleOrbit.Chart
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
def canonicalTarget (i : ChartName) (x : VectorAt 56) := ∃ v : Params, ZeroSlots 8 v ∧ originalOutput i v=make x ∧ originalGuard i v
/-- Same original real chart and gate label, when the eight operand-parameter
families contain no constant column, as in the original finite table source. -/
theorem canonical_target_of_history (i : ChartName) (x : VectorAt 56)
    (h : word56 (originalWord i) x) : canonicalTarget i x := by
  obtain ⟨hn,V,hh,hp⟩:=h
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (make_height x) hn
  obtain ⟨v,zero,hr,hy⟩ := word_lifts_canonical hh (in_table i) hp
  rcases i with l|l
  · cases l with
    | h17 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx16,hx32,hx56⟩ := Path17.free_columns_eq v hr
      have he : Path17.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx16 ▸ (hr 16 (by decide +kernel)).2.2),(hx32 ▸ (hr 32 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h18 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx16,hx32,hx24,hx56⟩ := Path18.free_columns_eq v hr
      have he : Path18.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx16 ▸ (hr 16 (by decide +kernel)).2.2),(hx32 ▸ (hr 32 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h22 =>
      obtain ⟨ho,hx2,hx4,hx8,hx16,hx24,hx48,hx28,hx56⟩ := Path22.free_columns_eq v hr
      have he : Path22.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx16 ▸ (hr 16 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx48 ▸ (hr 48 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h23 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx16,hx40,hx56⟩ := Path23.free_columns_eq v hr
      have he : Path23.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx16 ▸ (hr 16 (by decide +kernel)).2.2),(hx40 ▸ (hr 40 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h24 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx16,hx28,hx56⟩ := Path24.free_columns_eq v hr
      have he : Path24.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx16 ▸ (hr 16 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h25 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx16,hx28,hx24,hx56⟩ := Path25.free_columns_eq v
      have he : Path25.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx16 ▸ (hr 16 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h28 =>
      obtain ⟨ho,hx2,hx4,hx8,hx16,hx20,hx40,hx36,hx56⟩ := Path28.free_columns_eq v
      have he : Path28.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx16 ▸ (hr 16 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx40 ▸ (hr 40 (by decide +kernel)).2.2),(hx36 ▸ (hr 36 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h29 =>
      obtain ⟨ho,hx2,hx4,hx8,hx16,hx20,hx40,hx36,hx56⟩ := Path29.free_columns_eq v
      have he : Path29.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx16 ▸ (hr 16 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx40 ▸ (hr 40 (by decide +kernel)).2.2),(hx36 ▸ (hr 36 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h30 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx20,hx16,hx40,hx56⟩ := Path30.free_columns_eq v
      have he : Path30.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx16 ▸ (hr 16 (by decide +kernel)).2.2),(hx40 ▸ (hr 40 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h31 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx20,hx16,hx36,hx56⟩ := Path31.free_columns_eq v
      have he : Path31.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx16 ▸ (hr 16 (by decide +kernel)).2.2),(hx36 ▸ (hr 36 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h35 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx48,hx36,hx56⟩ := Path35.free_columns_eq v
      have he : Path35.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx48 ▸ (hr 48 (by decide +kernel)).2.2),(hx36 ▸ (hr 36 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h36 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx48,hx32,hx56⟩ := Path36.free_columns_eq v hr
      have he : Path36.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx48 ▸ (hr 48 (by decide +kernel)).2.2),(hx32 ▸ (hr 32 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h37 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx48,hx28,hx56⟩ := Path37.free_columns_eq v hr
      have he : Path37.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx48 ▸ (hr 48 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h38 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx20,hx48,hx56⟩ := Path38.free_columns_eq v
      have he : Path38.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx48 ▸ (hr 48 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h39 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx20,hx44,hx56⟩ := Path39.free_columns_eq v
      have he : Path39.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx44 ▸ (hr 44 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h40 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx20,hx36,hx56⟩ := Path40.free_columns_eq v
      have he : Path40.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx36 ▸ (hr 36 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h41 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx20,hx32,hx56⟩ := Path41.free_columns_eq v
      have he : Path41.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx32 ▸ (hr 32 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h42 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx20,hx32,hx56⟩ := Path42.free_columns_eq v
      have he : Path42.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx32 ▸ (hr 32 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h43 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx20,hx28,hx56⟩ := Path43.free_columns_eq v
      have he : Path43.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h44 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx20,hx28,hx56⟩ := Path44.free_columns_eq v
      have he : Path44.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | h46 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx20,hx40,hx28,hx56⟩ := Path46.free_columns_eq v hr
      have he : Path46.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx40 ▸ (hr 40 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
  · cases l with
    | t32 =>
      obtain ⟨ho,hx2,hx4,hx6,hx8,hx16,hx32,hx24,hx56⟩ := Tilt32.free_columns_eq v
      have he : Tilt32.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx6 ▸ (hr 6 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx16 ▸ (hr 16 (by decide +kernel)).2.2),(hx32 ▸ (hr 32 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | t45 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx24,hx14,hx28,hx56⟩ := Tilt45.free_columns_eq v hr
      have he : Tilt45.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx14 ▸ (hr 14 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | t47 =>
      obtain ⟨ho,hx2,hx4,hx8,hx12,hx14,hx28,hx26,hx56⟩ := Tilt47.free_columns_eq v
      have he : Tilt47.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx12 ▸ (hr 12 (by decide +kernel)).2.2),(hx14 ▸ (hr 14 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx26 ▸ (hr 26 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | t48 =>
      obtain ⟨ho,hx2,hx4,hx8,hx10,hx14,hx28,hx24,hx56⟩ := Tilt48.free_columns_eq v
      have he : Tilt48.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx10 ▸ (hr 10 (by decide +kernel)).2.2),(hx14 ▸ (hr 14 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | t49 =>
      obtain ⟨ho,hx2,hx4,hx6,hx8,hx14,hx28,hx22,hx56⟩ := Tilt49.free_columns_eq v
      have he : Tilt49.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx6 ▸ (hr 6 (by decide +kernel)).2.2),(hx8 ▸ (hr 8 (by decide +kernel)).2.2),(hx14 ▸ (hr 14 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx22 ▸ (hr 22 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | t52 =>
      obtain ⟨ho,hx2,hx4,hx6,hx10,hx20,hx16,hx40,hx56⟩ := Tilt52.free_columns_eq v
      have he : Tilt52.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx6 ▸ (hr 6 (by decide +kernel)).2.2),(hx10 ▸ (hr 10 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx16 ▸ (hr 16 (by decide +kernel)).2.2),(hx40 ▸ (hr 40 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | t53 =>
      obtain ⟨ho,hx2,hx4,hx6,hx10,hx20,hx16,hx36,hx56⟩ := Tilt53.free_columns_eq v
      have he : Tilt53.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx6 ▸ (hr 6 (by decide +kernel)).2.2),(hx10 ▸ (hr 10 (by decide +kernel)).2.2),(hx20 ▸ (hr 20 (by decide +kernel)).2.2),(hx16 ▸ (hr 16 (by decide +kernel)).2.2),(hx36 ▸ (hr 36 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | t54 =>
      obtain ⟨ho,hx2,hx4,hx6,hx10,hx14,hx28,hx24,hx56⟩ := Tilt54.free_columns_eq v
      have he : Tilt54.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx6 ▸ (hr 6 (by decide +kernel)).2.2),(hx10 ▸ (hr 10 (by decide +kernel)).2.2),(hx14 ▸ (hr 14 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | t55 =>
      obtain ⟨ho,hx2,hx4,hx6,hx7,hx14,hx28,hx21,hx56⟩ := Tilt55.free_columns_eq v
      have he : Tilt55.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx6 ▸ (hr 6 (by decide +kernel)).2.2),(hx7 ▸ (hr 7 (by decide +kernel)).2.2),(hx14 ▸ (hr 14 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx21 ▸ (hr 21 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | t56 =>
      obtain ⟨ho,hx2,hx4,hx5,hx10,hx14,hx28,hx24,hx56⟩ := Tilt56.free_columns_eq v
      have he : Tilt56.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx5 ▸ (hr 5 (by decide +kernel)).2.2),(hx10 ▸ (hr 10 (by decide +kernel)).2.2),(hx14 ▸ (hr 14 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx24 ▸ (hr 24 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
    | t57 =>
      obtain ⟨ho,hx2,hx4,hx5,hx9,hx14,hx28,hx23,hx56⟩ := Tilt57.free_columns_eq v
      have he : Tilt57.output v=make x := ho.symm.trans hy
      exact ⟨v,zero,he,(hx2 ▸ (hr 2 (by decide +kernel)).2.2),(hx4 ▸ (hr 4 (by decide +kernel)).2.2),(hx5 ▸ (hr 5 (by decide +kernel)).2.2),(hx9 ▸ (hr 9 (by decide +kernel)).2.2),(hx14 ▸ (hr 14 (by decide +kernel)).2.2),(hx28 ▸ (hr 28 (by decide +kernel)).2.2),(hx23 ▸ (hr 23 (by decide +kernel)).2.2),(hx56 ▸ (hr 56 (by decide +kernel)).2.2),(congrArg natDegree he).trans hd⟩
theorem canonical_target_iff (i : ChartName) (x : VectorAt 56) : word56 (originalWord i) x ↔ canonicalTarget i x := by
  refine ⟨canonical_target_of_history i x,?_⟩
  rintro ⟨v,_,eq,gr⟩
  exact (actual_iff_original_chart i x).2 ⟨v,eq,gr⟩
/-- A single fixed named table chart for each target, with the published
nonconstant input coordinates, all original exact degree guards, and the free
output constant. This is an equivalence, not an assertion of density. -/
theorem density_iff_original_canonical_charts :
    Dense full56 ↔ ∀ x : VectorAt 56, ∃ i : ChartName, ∀ ε : ℝ, 0<ε →
      ∃ v : Params, ZeroSlots 8 v ∧ originalGuard i v ∧ ∃ y, originalOutput i v=make y ∧ dist x y<ε := by
  rw [OriginalEndpoint.exact_target_reduction]
  constructor
  · intro hall x
    obtain ⟨l,hl,h⟩:=hall x
    obtain ⟨i,rfl⟩:=has_name hl
    refine ⟨i,?_⟩
    intro ε pos
    obtain ⟨y,hy,hxy⟩:=h ε pos
    obtain ⟨v,sz,e,d⟩:=canonical_target_of_history i y hy
    exact ⟨v,sz,d,y,e,hxy⟩
  · intro hall x
    obtain ⟨i,h⟩:=hall x
    refine ⟨originalWord i,in_table i,?_⟩
    intro ε pos
    obtain ⟨v,sz,d,y,e,hxy⟩:=h ε pos
    exact ⟨y,(canonical_target_iff i y).2 ⟨v,sz,e,d⟩,hxy⟩
#print axioms canonical_target_iff
#print axioms density_iff_original_canonical_charts
end
end MF25.ChapterSix.PhysicalWord
end
