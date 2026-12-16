import ParityHistTrue
import ParityChartC3Setup
/-! Reduction with the actual basis, enlargement, box, contraction,
weighted graph maps, endpoint cutoff and genuine two-half-step tests
chosen before the small-step limit. Only the two stated mathematical
obligations remain; neither is an assumed C.3 estimate. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096


def LocalGeometricQuestion : Prop :=
  ∀ (b : OrthonormalBasis (Fin 3) ℝ E3), b 0 = unitAxis →
    ∀ X m ρ : ℝ, 0 < m → m < sLo → transverseBound ≤ X → 0 ≤ ρ → ρ < 1 →
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η →
      ∀ B : PhysicalC3Data η b X m ρ, LocalCounts B.D B.cone
        (physicalGuards η b openChoice) (Icc sLo sHi)

theorem geometric_suffices (h : LocalGeometricQuestion) :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η → PhysicalBlocks η := by
  obtain ⟨b,hb⟩ := exists_axis_basis
  obtain ⟨m,X,ρ,hm,hm',hX,hρ,hρ',hB⟩ := original_C3_physical_data hb
  filter_upwards [hB,h b hb X m ρ hm hm' hX hρ hρ'] with η hh hw he
  obtain ⟨B,_⟩ := hh he 1 one_pos
  have hn : 0 ≤ transverseBound := by
    have hp : 0 < eps := by norm_num [eps]
    unfold transverseBound
    positivity
  refine ⟨b,B.D,B.cone,B.C,B.κ,X,sLo-m,m,B.guardData,B.good,B.hk,B.ctrl,hn.trans hX,hX,
    B.hBox,sub_pos.mpr hm',hm,?_,?_,?_,?_,hw he B⟩
  · rw [B.hSpan]; exact fun _ hh => hh.1
  · rw [B.hSpan]
  · rw [B.hSpan];exact isCompact_Icc
  · rw [B.hSpan];exact convex_Icc _ _

theorem paper_of_geometric_and_single (h : LocalGeometricQuestion)
    (hr : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → NoSingle η) : PaperStatement :=
  paper_of_noSingle_and_blocks hr (geometric_suffices h)

#print axioms geometric_suffices
#print axioms paper_of_geometric_and_single

end MAIS.CoinLine.ParityChart
