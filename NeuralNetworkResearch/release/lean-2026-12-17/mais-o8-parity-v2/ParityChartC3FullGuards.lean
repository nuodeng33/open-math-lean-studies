import ParityChartC3Ready
import ParityChartC7FullInputs

/-! # The original C.7 cone and true two-step guards coexist on the same slab. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem original_cone_with_true_guards {ι : Type} [Fintype ι] (mask : ι → Choice)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis)
    {s₀ s₁ Xmin : ℝ} (hs₀ : 0<s₀) (hspan : s₀≤s₁)
    (hq : ∀ s ∈ Icc s₀ s₁, 0<qRay s ∧ qRay s<1) :
    ∃ X ρ : ℝ, Xmin≤X ∧ 0≤ρ ∧ ρ<1 ∧
      ∀ᶠ η in 𝓝 (0:ℝ), 0<η → ∀ Rmax>0,
        ∃ D : Dynamics ι, ∃ C κ : ℝ, ∃ G : Cone D,
          Local D ∧ InverseControl D C κ ∧ ActualGuardSlab η b D mask ∧
          D.R≤Rmax ∧ D.ρ=ρ ∧ D.ρ<D.θ ∧ 0≤D.k ∧ D.box=closedBall (0:Plane) X ∧ D.span=Icc s₀ s₁ ∧
          (∀ a, D.rad a=pairRadMap η b (mask a)) ∧
          (∀ a, D.drift a=pairDriftMap η b (mask a)) ∧
          (∀ a, D.F a=pairPlane η b (mask a)) ∧
          ∀ a, G.P a=fderiv ℝ (orthoPair η b (mask a)) := by
  obtain ⟨X,ρ,hX,hρ,hρ',hC⟩ := original_c7_cone mask hb (Xmin:=Xmin) hspan hq
  let K := Icc s₀ s₁ ×ˢ closedBall (0:Plane) X
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hs (y : ℝ × Plane) (hy : y∈K) : 0<qRay y.1 ∧ qRay y.1^2<1 := by
    have h := hq y.1 hy.1
    exact ⟨h.1,by nlinarith [h.1,h.2]⟩
  have hI := Filter.eventually_all.mpr (fun a : ι => ideal_rates_small_step b (mask a) hK hs)
  refine ⟨X,ρ,hX,hρ,hρ',?_⟩
  filter_upwards [hC,hI] with η hCη hIη
  intro hη Rmax hRm
  have hAxis (a : ι) (y : ℝ × Plane) (hy : y∈K) :
      0<rate η b (mask a) 1 (0,y) ∧
      0<rate η b Length827Bridge.full (-1) (orthoStep η b (mask a) 1 (0,y)) ∧
      pairRate η b (mask a) (0,y)<1 := by
    obtain ⟨h1,h2,h3⟩ := hIη a y hy
    rw [show ((0:ℝ),y)=(0,y.1,y.2) from rfl]
    refine ⟨?_,?_,?_⟩
    · rw [idealRate_eq hη hb]; exact h1
    · rw [orthoStep_zero hη hb,idealRate_eq hη hb];exact h2
    · rw [pairRate,idealRate_eq hη hb,orthoStep_zero hη hb,idealRate_eq hη hb]; exact h3
  obtain ⟨R₀,hR₀,hGuard⟩ := actualGuardSlab_small_radius mask hη hb hs₀ hAxis
  obtain ⟨D,C,κ,G,L,I,hD,hDρ,hθ,hk,hB,hS,hr,hd,hF,hDP⟩ := hCη hη (min Rmax R₀) (lt_min hRm hR₀)
  have hImage (a : ι) : History.image D a=orthoPair η b (mask a) := by
    funext u
    rw [History.image,hr a,hd a,hF a,pair_normal_form]
    rfl
  exact ⟨D,C,κ,G,L,I,hGuard D (hD.trans (min_le_right _ _)) hB hS hImage,
    hD.trans (min_le_left _ _),hDρ,hθ,hk,hB,hS,hr,hd,hF,hDP⟩

#print axioms original_cone_with_true_guards



end MAIS.CoinLine.ParityChart
