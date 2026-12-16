import ParityHistPermit
import ParityHistEntry
import ParityChartC3Identify
import ParitySingleJoin
/-! Feed the two true phase-space tests into the published statement,
rather than a surrogate radial-probability model. All measure, chart
cutoff, shadowing and infinite-history transfer has been discharged.
The remaining hypotheses are explicitly geometric and single-tie. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096

open MAIS.CoinLine.ParityGaussian
open scoped Classical

variable {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}

theorem openChoice_unique (b : OrthonormalBasis (Fin 3) ℝ E3)
    (a a' : OpenMasks b) (h : ∀ i : Site, H i = 0 →
      (i ∈ pattern (openChoice a) ↔ i ∈ pattern (openChoice a'))) : a = a' := by
  apply openChoice_tied_injective b
  change (pattern (openChoice a)).filter (fun i => H i = 0) =
    (pattern (openChoice a')).filter (fun i => H i = 0)
  ext i
  simp only [mem_filter]
  exact ⟨fun hi => ⟨(h i hi.2).mp hi.1,hi.2⟩,fun hi => ⟨(h i hi.2).mpr hi.1,hi.2⟩⟩

def PhysicalBlocks (η : ℝ) :=
  ∃ b : OrthonormalBasis (Fin 3) ℝ E3, ∃ D : Dynamics (OpenMasks b),
    ∃ G : Cone D, ∃ C κ X s₀ margin : ℝ,
    ActualGuardSlab η b D openChoice ∧ Local D ∧ 0 ≤ D.k ∧ InverseControl D C κ ∧
    0 ≤ X ∧ transverseBound ≤ X ∧ D.box = closedBall (0:Plane) X ∧
    0 < s₀ ∧ 0 < margin ∧ D.span ⊆ Ici s₀ ∧ Icc (sLo-margin) (sHi+margin) ⊆ D.span ∧
    IsCompact D.span ∧ Convex ℝ D.span ∧
    LocalCounts D G (physicalGuards η b openChoice) (Icc sLo sHi)

theorem local_of_blocks :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η → PhysicalBlocks η → LocalXI η := by
  obtain ⟨d,hd,hd',hc⟩ := compare_constants qBounds.2.1 qBounds.2.2
  filter_upwards [guarded hd (by linarith)] with η h
  intro he ht
  obtain ⟨δ,hδ,hg⟩ := h he
  obtain ⟨b,D,G,C,κ,X,s₀,margin,
    ha,L,hk,hctrl,hX,hB,hbox,hs₀,hm,hs,hLong,hcomp,hconv,hc'⟩ := ht
  have hCompact : IsCompact (slab D) := isCompact_Icc.prod (hcomp.prod D.compact)
  have hConvex : Convex ℝ (slab D) := by
    rw [slab,hbox]
    exact (convex_Icc ..).prod (hconv.prod (convex_closedBall ..))
  have hv := physical_windows L hk hctrl G ha.axis_basis hX hbox hCompact hConvex
    ha.image_eq (openChoice_unique b) hc'
  have hcut := original_entry_exact_small_cutoff ha L hg hδ hm hB hbox hLong hs hs₀ hcomp
  exact local_of_entry_density he hd hd' hc hg hδ
    (entryArea_windows ha.toPhysicalHistory (physical_borel hCompact ha.image_eq) hv L hs₀ hs hcut)

theorem paper_of_noSingle_and_blocks
    (hr : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → NoSingle η)
    (ht : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → PhysicalBlocks η) :
    PaperStatement := by
  refine paper_of_local_inputs ?_ ?_
  · filter_upwards [hr] with η h
    exact fun he => (ray_exact he).mpr (h he)
  · filter_upwards [local_of_blocks,ht] with η h h'
    exact fun he => h he (h' he)

#print axioms local_of_blocks
#print axioms paper_of_noSingle_and_blocks

end MAIS.CoinLine.ParityChart
