import ParityChartC3Identify
import ParityChartC3FullGuards
import ParityChartC3Interval

/-! # All original physical inputs for the Appendix C.3 history comparison.
This package does not assume the numerical probability comparison: it identifies
the exact physical quantity to which a proved guarded-history density applies. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

structure PhysicalC3Data (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (X m ρ : ℝ) where
  D : Dynamics (OpenMasks b)
  C : ℝ
  κ : ℝ
  cone : Cone D
  good : Local D
  ctrl : InverseControl D C κ
  guardData : ActualGuardSlab η b D openChoice
  hrho : D.ρ=ρ
  hk : 0≤D.k
  hBox : D.box=closedBall (0:Plane) X
  hSpan : D.span=Icc (sLo-m) (sHi+m)
  hradius : ∀ a, D.rad a=pairRadMap η b (openChoice a)
  hdrift : ∀ a, D.drift a=pairDriftMap η b (openChoice a)
  hPlane : ∀ a, D.F a=pairPlane η b (openChoice a)
  hDeriv : ∀ a, cone.P a=fderiv ℝ (orthoPair η b (openChoice a))
  agrees : ∀ r>0, History.agrees D (physicalGuards η b openChoice) r
    (fun n z => finiteLong η b n (r,z))
  limit : ∀ r>0, ∀ v ∈ forever D (physicalGuards η b openChoice) r,
    Tendsto (fun n => finiteLong η b n (r,v)) atTop (𝓝 (terminalCoord η b (r,v)))
  entry : ∀ {d δ : ℝ}, 0<δ → Guarded η d δ →
    ∀ᶠ R : ℝ in 𝓝[>] (0:ℝ), ∀ r ∈ Ioo 0 R,
      fiber (entryCoords η δ R b) r=forever D (physicalGuards η b openChoice) r ∩
        (fun v => terminalCoord η b (r,v)) ⁻¹' Ioc sLo sHi

theorem original_C3_physical_data {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis) :
    ∃ m X ρ : ℝ, 0<m ∧ m<sLo ∧ transverseBound≤X ∧ 0≤ρ ∧ ρ<1 ∧
      ∀ᶠ η in 𝓝 (0:ℝ), 0<η → ∀ Rmax>0,
        ∃ B : PhysicalC3Data η b X m ρ, B.D.R≤Rmax := by
  obtain ⟨m,hm,hm₀,hq⟩ := enlarged_terminal_interval
  have hs₀ : 0<sLo-m := sub_pos.mpr hm₀
  have hsLoHi : sLo-m≤sHi+m :=
    (sub_le_self _ hm.le).trans (sLo_le_sHi.trans (le_add_of_nonneg_right hm.le))
  obtain ⟨X,ρ,hX,hρ,hρ',h⟩ := original_cone_with_true_guards (b:=b)
    (mask:=openChoice (b:=b)) hb (Xmin:=transverseBound) hs₀ hsLoHi hq
  refine ⟨m,X,ρ,hm,hm₀,hX,hρ,hρ',?_⟩
  filter_upwards [h] with η hη hpos Rmax hRmax
  obtain ⟨D,C,κ,G,L,I,A,hR,hDρ,hθ,hk,hB,hS,hr,hd,hF,hDeriv⟩ := hη hpos Rmax hRmax
  have hSpan : D.span⊆Ici (sLo-m) := by rw [hS]; exact fun _ hv => hv.1
  have hCompact : IsCompact D.span := by rw [hS]; exact isCompact_Icc
  refine ⟨⟨D,C,κ,G,L,I,A,hDρ,hk,hB,hS,hr,hd,hF,hDeriv,?_,?_,?_⟩,hR⟩
  · intro r hr n w v hBox hW
    exact physicalHistory_agrees A.toPhysicalHistory hr n w v hBox hW
  · intro r hr v hv
    exact physical_forever_tendsto A.toPhysicalHistory L hr hs₀ hSpan hv
  · intro d δ hδ hg
    exact original_entry_exact_small_cutoff A L hg hδ hm hX hB (by rw [hS]) hSpan hs₀ hCompact

#print axioms original_C3_physical_data


end MAIS.CoinLine.ParityChart
