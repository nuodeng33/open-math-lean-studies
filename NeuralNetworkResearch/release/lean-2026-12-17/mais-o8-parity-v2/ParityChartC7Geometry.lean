import ParityChartC7ActualBlocks
import ParityChartC7Constants
import ParityChartC2Shrink

/-! # Actual finite-mask cone geometry. Log-determinant variation is handled
separately; this structure provides the genuine derivative and its slope cone. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem compact_derivative_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {K : Set Box} (hK : IsCompact K) {f : Box → F} (h : ∀ z ∈ K, AnalyticAt ℝ f z) :
    ∃ C ≥ 0, ∀ z ∈ K, ‖fderiv ℝ f z‖ ≤ C := by
  have hc : ContinuousOn (fun z : Box => ‖fderiv ℝ f z‖) K := by
    intro z hz
    have hD : ContDiffAt ℝ 1 f z := (h z hz).contDiffAt
    exact ((hD.fderiv_right (m:=0) (by norm_num)).continuousAt.norm).continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.image_of_continuousOn hc).bddAbove
  exact ⟨max 0 C,le_max_left _ _,fun z hz => (hC ⟨z,hz,rfl⟩).trans (le_max_right _ _)⟩

structure Geometry {ι : Type} (D : Dynamics ι) (P : ι → Box → Tangent) (M H : ℝ) : Prop where
  hM : 0 < M
  hH : 0 ≤ H
  diff : ∀ a u, u ∈ slab D → HasFDerivAt (image D a) (P a u) u
  smooth : ∀ a u, u ∈ slab D → ContDiffAt ℝ 1 (P a) u
  invertible : ∀ a u, u ∈ slab D → ∀ A, smallSlope M A (H*D.R) → (base (P a u) A).det ≠ 0
  flat : ∀ a u, u ∈ slab D → u.1=0 →
    (P a u).comp (graph 0) = (graph 0).comp (base (P a u) 0)
  advance : ∀ a u, u ∈ slab D → ∀ t ∈ Icc u.1 D.R, ∀ A, smallSlope M A (H*t) →
    ∃ A', (P a u).comp (graph A)=(graph A').comp (base (P a u) A) ∧
      smallSlope M A' (H*(t*D.θ))

theorem physical_c7_geometry {ι : Type} [Finite ι] (D : Dynamics ι) (mask : ι → Choice)
    {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3} {s₀ s₁ X e A : ℝ}
    (hθ : D.ρ<D.θ) (hθ' : D.θ<1)
    (hBox : D.box=closedBall (0:Plane) X) (hS : D.span=Icc s₀ s₁)
    (hr : ∀ a, D.rad a=pairRadMap η b (mask a))
    (hd : ∀ a, D.drift a=pairDriftMap η b (mask a))
    (hF : ∀ a, D.F a=pairPlane η b (mask a))
    (hD : ∀ a, ActualSlabData η b (mask a) D.R s₀ s₁ X D.ρ e A)
    (hGap : ∀ s ∈ Icc s₀ s₁, 1 ≤ dilation s-e) :
    ∃ (R : ℝ) (hR : 0<R), R≤D.R ∧
      ∃ M H : ℝ, Geometry (History.shrink D R hR)
        (fun a z => fderiv ℝ (orthoPair η b (mask a)) z) M H := by
  classical
  let K := chartSlab D.R s₀ s₁ X
  have hK : IsCompact K := chartSlab_compact _ _ _ _
  have hNZ (a : ι) (u : Box) (hu : u ∈ K) :
      rate η b (mask a) 1 u ≠ 0 ∧
      rate η b Length827Bridge.full (-1) (orthoStep η b (mask a) 1 u) ≠ 0 :=
    ⟨((hD a).rates u hu).1.ne',((hD a).rates u hu).2.1.ne'⟩
  have hBound (a : ι) : ∃ C ≥ 0, ∀ u ∈ K,
      ‖fderiv ℝ (pairRate η b (mask a)) u‖ ≤ C ∧
      ‖fderiv ℝ (pairLongError η b (mask a)) u‖ ≤ C ∧
      ‖fderiv ℝ (pairPlane η b (mask a)) u‖ ≤ C ∧
      ‖fderiv ℝ (orthoPair η b (mask a)) u‖ ≤ C := by
    obtain ⟨C1,hC1,h1⟩ := compact_derivative_bound hK (fun u hu => pairRate_analytic (hNZ a u hu).1)
    obtain ⟨C2,hC2,h2⟩ := compact_derivative_bound hK (fun u hu => pairLongError_analytic (hNZ a u hu).1)
    obtain ⟨C3,hC3,h3⟩ := compact_derivative_bound hK (fun u hu =>
      pairPlane_analytic (hNZ a u hu).1 (hNZ a u hu).2)
    obtain ⟨C4,hC4,h4⟩ := compact_derivative_bound hK (fun u hu =>
      orthoPair_analytic (hNZ a u hu).1 (hNZ a u hu).2)
    exact ⟨C1+C2+C3+C4,by positivity,fun u hu =>
      ⟨(h1 u hu).trans (by linarith),(h2 u hu).trans (by linarith),
        (h3 u hu).trans (by linarith),(h4 u hu).trans (by linarith)⟩⟩
  choose C₀ hC₀ hAll using hBound
  obtain ⟨C',hC'⟩ := (Set.finite_range C₀).bddAbove
  let C := max 0 C'
  have hC : 0≤C := le_max_left _ _
  have hC₁ (a : ι) : C₀ a ≤ C := (hC' ⟨a,rfl⟩).trans (le_max_right _ _)
  obtain ⟨M,H,γ,ν,T,ε,R,hM,hH,hγ,hT,hε,hR,hRD,hCM,hRoom,hGrow,hSmall⟩ :=
    cone_pick_constants D.hρ hθ hθ' hC D.hR
  let D' := History.shrink D R hR
  have hs' {u : Box} (hu : u ∈ slab D') : u ∈ K := by
    have hh := shrink_slab_subset hR hRD hu
    simpa only [K,chartSlab,slab,hBox,hS] using hh
  have hB (a : ι) (u : Box) (hu : u ∈ slab D') :
      let P := fderiv ℝ (orthoPair η b (mask a)) u
      |(P (1,0)).1| ≤ T ∧
      (∀ v : Base, |(P (0,v)).1|≤(C*u.1)*wBase M v) ∧
      wBase M (P (1,0)).2≤M*C ∧
      ∀ v : Base, ν*wBase M v≤wBase M (base P 0 v) := by
    have hR' : |pairRate η b (mask a) u|≤D.ρ := by
      have hh := (hD a).rates u (hs' hu)
      rw [abs_of_pos (show 0 < pairRate η b (mask a) u from mul_pos hh.1 hh.2.1)]
      exact hh.2.2
    obtain ⟨h1,h2,h3,h4⟩ := hAll a u (hs' hu)
    have hD' := (hD a).diff u (hs' hu)
    have hG := hGap u.2.1 (hs' hu).2.1
    obtain ⟨hα,hβ,hCol,hBase⟩ := actual_c7_weighted_blocks (hNZ a u (hs' hu)).1
      (hNZ a u (hs' hu)).2 hC hM hu.1.1 hR' (h1.trans (hC₁ a)) (h2.trans (hC₁ a))
      (h3.trans (hC₁ a)) (h4.trans (hC₁ a))
      (transverse_norm_expansion hD' hG) (hSmall u.1 hu.1).2 hCM
    refine ⟨hα.trans (hSmall u.1 hu.1).1,hβ,hCol,?_⟩
    intro v
    have hh := hBase v
    rw [hε,sub_sub_cancel] at hh
    exact hh
  refine ⟨R,hR,hRD,M,H,zero_lt_one.trans_le hM,hH,?_,?_,?_,?_,?_⟩
  · intro a u hu
    have hEq : image D' a = orthoPair η b (mask a) := by
      funext v
      change (D.rad a v,v.2.1+D.drift a v,D.F a v) = _
      rw [hr a,hd a,hF a,pair_normal_form]
      rfl
    rw [hEq]
    exact (orthoPair_analytic (hNZ a u (hs' hu)).1 (hNZ a u (hs' hu)).2).differentiableAt.hasFDerivAt
  · intro a u hu
    have hA : ContDiffAt ℝ 2 (orthoPair η b (mask a)) u :=
      (orthoPair_analytic (hNZ a u (hs' hu)).1 (hNZ a u (hs' hu)).2).contDiffAt
    exact hA.fderiv_right (m:=1) (by norm_num)
  · intro a u hu A' hA'
    exact cone_blocks_invertible (zero_lt_one.trans_le hM) hγ (mul_nonneg (zero_le_one.trans hM) hC)
      hRoom hA' (hB a u hu).2.2.2 (hB a u hu).2.2.1
  · intro a u hu h0
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (orthoPair η b (mask a)) u (0,v) =
      (0,base (fderiv ℝ (orthoPair η b (mask a)) u) 0 v)
    apply Prod.ext
    · rw [physical_pair_derivative (hNZ a u (hs' hu)).1 (hNZ a u (hs' hu)).2,h0]
      simp
    · rfl
  · intro a u hu t ht A' hA'
    obtain ⟨h0,hb,hCol,hBase⟩ := hB a u hu
    exact (cone_blocks (zero_lt_one.trans_le hM) hγ hC
      (mul_nonneg (zero_le_one.trans hM) hC) hH (D.hρ.trans hθ.le) hT
      hu.1.1 ht.1 ht.2 hRoom hGrow hA' hBase hCol h0 hb).2

#print axioms physical_c7_geometry


end MAIS.CoinLine.ParityChart
