import ParityChartC2ActualInverse
import ParityChartC2LocalSpec
import ParityChartC2Lips

/-! # The literal C.2 maps instantiate the C.6 finite-history chart.
The radius may be shrunk to meet later determinant bounds without changing
the transverse box, bound on the pair multiplier, or the contraction theta. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

def chartSlab (r s₀ s₁ X : ℝ) : Set Box :=
  Icc 0 r ×ˢ (Icc s₀ s₁ ×ˢ closedBall (0:Plane) X)

def chartParams (r s₀ s₁ : ℝ) : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc s₀ s₁

theorem chartSlab_compact (r s₀ s₁ X : ℝ) : IsCompact (chartSlab r s₀ s₁ X) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))

theorem chartSlab_convex (r s₀ s₁ X : ℝ) : Convex ℝ (chartSlab r s₀ s₁ X) :=
  (convex_Icc ..).prod ((convex_Icc ..).prod (convex_closedBall _ _))

structure ActualSlabData (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice)
    (R s₀ s₁ X ρ e A : ℝ) : Prop where
  rates : ∀ z ∈ chartSlab R s₀ s₁ X, 0 < rate η b m 1 z ∧
    0 < rate η b Length827Bridge.full (-1) (orthoStep η b m 1 z) ∧ pairRate η b m z ≤ ρ
  drift : ∀ z ∈ chartSlab R s₀ s₁ X, |pairDriftMap η b m z| ≤ A*z.1^2
  value : ∀ z ∈ chartSlab R s₀ s₁ X, dist (pairPlane η b m z) (affinePair b m z.2) ≤ e
  diff : ∀ z ∈ chartSlab R s₀ s₁ X,
    ‖transverseD (pairPlane η b m) z-affineDerivative z.2.1‖ ≤ e

theorem actualSlabData_of_uniform {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3} {m : Choice}
    {R s₀ s₁ X ρ e A : ℝ}
    (h : ∀ r ∈ Icc 0 R, ∀ y ∈ Icc s₀ s₁ ×ˢ closedBall (0:Plane) X,
      0 < rate η b m 1 (r,y) ∧
      0 < rate η b Length827Bridge.full (-1) (orthoStep η b m 1 (r,y)) ∧
      pairRate η b m (r,y) < ρ ∧
      |(orthoPair η b m (r,y)).2.1-y.1| ≤ A*r^2 ∧
      dist (pairPlane η b m (r,y)) (affinePair b m y) < e ∧
      ‖transverseD (pairPlane η b m) (r,y)-affineDerivative y.1‖ < e) :
    ActualSlabData η b m R s₀ s₁ X ρ e A := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨h1,h2,h3,_⟩ := h z.1 hz.1 z.2 hz.2
    exact ⟨h1,h2,h3.le⟩
  · intro z hz
    have hh := (h z.1 hz.1 z.2 hz.2).2.2.2.1
    change |(orthoPair η b m z).2.1-z.2.1| ≤ _ at hh
    rw [pair_normal_form] at hh
    simpa only [pairDriftMap,add_sub_cancel_left] using hh
  · exact fun z hz => (h z.1 hz.1 z.2 hz.2).2.2.2.2.1.le
  · exact fun z hz => (h z.1 hz.1 z.2 hz.2).2.2.2.2.2.le

theorem actual_c6_local {ι : Type} [Finite ι] (mask : ι → Choice)
    {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {R₀ Rmax s₀ s₁ X ρ cap γ e A At : ℝ}
    (hR₀ : 0 < R₀) (hRmax : 0 < Rmax) (hX : 0 ≤ X) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (he : 0 ≤ e) (hA : 0 ≤ A) (hγ : 1 < γ) (hmargin : cap*X+At+cap*e≤X)
    (hRange : ∀ a, ∀ s ∈ Icc s₀ s₁, 0 < qRay s ∧ qRay s^2 ≤ cap ∧
      γ ≤ dilation s-e ∧ ‖affineTranslation b (mask a) s‖ ≤ At)
    (H : ∀ a, ActualSlabData η b (mask a) R₀ s₀ s₁ X ρ e A) :
    ∃ D : Dynamics ι, ∃ C κ : ℝ, Local D ∧ InverseControl D C κ ∧
      D.R≤Rmax ∧ D.ρ=ρ ∧ D.ρ<D.θ ∧ D.θ<1 ∧ 0 ≤ D.k ∧
      D.box=closedBall (0:Plane) X ∧ D.span=Icc s₀ s₁ ∧
      (∀ a, D.rad a=pairRadMap η b (mask a)) ∧
      (∀ a, D.drift a=pairDriftMap η b (mask a)) ∧
      (∀ a, D.F a=pairPlane η b (mask a)) := by
  classical
  have hRates (a : ι) (z : Box) (hz : z ∈ chartSlab R₀ s₀ s₁ X) :
      rate η b (mask a) 1 z ≠ 0 ∧
      rate η b Length827Bridge.full (-1) (orthoStep η b (mask a) 1 z) ≠ 0 :=
    ⟨((H a).rates z hz).1.ne',((H a).rates z hz).2.1.ne'⟩
  have hc (a : ι) := pairPlane_compact_lip (chartSlab_compact R₀ s₀ s₁ X)
    (chartSlab_convex R₀ s₀ s₁ X) (hRates a)
  choose C₀ hn₀ hL₀ using hc
  obtain ⟨C',hC'⟩ := (Set.finite_range C₀).bddAbove
  let C := max 0 C'
  have hC : 0 ≤ C := le_max_left _ _
  have hCC (a : ι) : C₀ a ≤ C := (hC' ⟨a,rfl⟩).trans (le_max_right _ _)
  have hInvAll (a : ι) := truePlane_box_inverse (η:=η) (b:=b) (m:=mask a)
    (P:=chartParams R₀ s₀ s₁) hX he hγ hC hmargin
    (fun p hp => hRange a p.2 hp.2)
    (fun p hp x hx => hRates a (p.1,p.2,x) ⟨hp.1,hp.2,hx⟩)
    (fun p hp x hx => (H a).value (p.1,p.2,x) ⟨hp.1,hp.2,hx⟩)
    (fun p hp x hx => (H a).diff (p.1,p.2,x) ⟨hp.1,hp.2,hx⟩)
    (fun p hp p' hp' x hx => by
      have h := hL₀ a (p.1,p.2,x) ⟨hp.1,hp.2,hx⟩ (p'.1,p'.2,x) ⟨hp'.1,hp'.2,hx⟩
      have hd : dist ((p.1,p.2,x):Box) (p'.1,p'.2,x) = dist p p' := by
        simp only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
      exact h.trans (by rw [hd]; exact mul_le_mul_of_nonneg_right (hCC a) dist_nonneg))
  choose inv hInv using hInvAll
  let κ := γ⁻¹
  let C₁ := C/γ
  have hk₀ : 0 ≤ κ := inv_nonneg.mpr ((zero_lt_one.trans hγ).le)
  have hk₁ : κ < 1 := inv_lt_one_of_one_lt₀ hγ
  have hC₁ : 0 ≤ C₁ := div_nonneg hC (zero_lt_one.trans hγ).le
  obtain ⟨θ,k,w,ε,hθ,hθ',ht,hkt,hk,hw,hw1,hε,hrW,hsW,hxW⟩ :=
    chart_weights_exist hρ hρ' hk₀ hk₁ hC₁
  let K := Icc s₀ s₁ ×ˢ closedBall (0:Plane) X
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsmall := Filter.eventually_all.mpr (fun a : ι =>
    pair_base_uniform_deriv (η:=η) (b:=b) (m:=mask a) hK
      (fun y hy => (hRates a (0,y) ⟨⟨le_rfl,hR₀.le⟩,hy⟩).1) hε)
  obtain ⟨R,hR,hRmin,hSmall⟩ := eventual_small_closed_radius hsmall (lt_min hR₀ hRmax)
  have hle : R ≤ R₀ := hRmin.trans (min_le_left _ _)
  have hcut (z : Box) (hz : z ∈ chartSlab R s₀ s₁ X) : z ∈ chartSlab R₀ s₀ s₁ X :=
    ⟨⟨hz.1.1,hz.1.2.trans hle⟩,hz.2⟩
  have hpa (z : Box) (hz : z ∈ chartSlab R s₀ s₁ X) : (z.1,z.2.1) ∈ chartParams R₀ s₀ s₁ :=
    ⟨(hcut z hz).1,hz.2.1⟩
  have hρ2 : 0 < 1-ρ^2 := by
    apply sub_pos.mpr
    nlinarith [sq_nonneg (1-ρ)]
  let D : Dynamics ι :=
    ⟨closedBall 0 X,isCompact_closedBall _ _,Icc s₀ s₁,R,hR,
      fun a => pairRadMap η b (mask a),
      fun a => pairDriftMap η b (mask a),
      fun a => pairPlane η b (mask a),
      fun a z => inv a (z.1,z.2.1) z.2.2,ρ,hρ,hρ',A/(1-ρ^2),div_nonneg hA hρ2.le,
      θ,ht,w,hw,k,hk⟩
  have hcut' (z : Box) (hz : z ∈ slab D) : z ∈ chartSlab R₀ s₀ s₁ X := hcut z hz
  have hI : InverseControl D C₁ κ := by
    refine ⟨hC₁,hk₀,hk₁,?_⟩
    intro a u v hu hv
    have h := (hInv a).2.2 (u.1,u.2.1) (hpa u hu) (v.1,v.2.1) (hpa v hv)
      u.2.2 hu.2.2 v.2.2 hv.2.2
    exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left (by
      rw [Prod.dist_eq]
      exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)) hC₁) _)
  refine ⟨D,C₁,κ,?_,hI,hRmin.trans (min_le_right _ _),rfl,hθ,hθ',(ht.trans hkt).le,rfl,rfl,fun _=>rfl,
    fun _=>rfl,fun _=>rfl⟩
  apply history_local_of_estimates hI hε.le hw1 hrW hsW hxW
  · intro a u hu
    have h := (H a).rates u (hcut' u hu)
    exact ⟨mul_nonneg hu.1.1 (mul_pos h.1 h.2.1).le,
      mul_le_mul_of_nonneg_left h.2.2 hu.1.1⟩
  · intro a u hu
    change |pairDriftMap η b (mask a) u| ≤ (A/(1-ρ^2))*(1-ρ^2)*u.1^2
    rw [div_mul_cancel₀ _ hρ2.ne']
    exact (H a).drift u (hcut' u hu)
  · intro a u hu
    exact ((hInv a).1 (u.1,u.2.1) (hpa u hu) u.2.2 hu.2.2).1
  · intro a u hu
    exact ((hInv a).1 (u.1,u.2.1) (hpa u hu) u.2.2 hu.2.2).2
  · intro a u hu hy
    exact (hInv a).2.1 (u.1,u.2.1) (hpa u hu) u.2.2 hu.2.2 hy
  · intro a u hu
    exact (pairRadMap_analytic (hRates a u (hcut' u hu)).1).continuousAt.continuousWithinAt
  · intro a u hu
    exact (pairDriftMap_analytic (hRates a u (hcut' u hu)).1).continuousAt.continuousWithinAt
  · intro a u v hu hv
    exact actual_base_lipschitz (chartSlab_convex R s₀ s₁ X) hv hu
      (fun z hz => (hRates a z (hcut z hz)).1)
      (fun z hz => by
        have h := (H a).rates (0,z.2) ⟨⟨le_rfl,hR₀.le⟩,hz.2⟩
        rw [abs_of_nonneg (show 0 ≤ pairRate η b (mask a) (0,z.2) from (mul_pos h.1 h.2.1).le)]
        exact h.2.2)
      (fun z hz => ((hSmall z.1 hz.1 a z.2 hz.2).1).le)
      (fun z hz => ((hSmall z.1 hz.1 a z.2 hz.2).2).le)

#print axioms actual_c6_local


end MAIS.CoinLine.ParityChart
