import ParityC3CompactMetric

noncomputable section
namespace MAIS.CoinLine.ParityChart.CompactC3
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.ParityChart MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096

variable {b : OrthonormalBasis (Fin 3) ℝ E3} {E c η X s s₀ s₁ ρ t d M : ℝ} {k : ℕ}
theorem folded_local_count (B : Data η b X s₀ s₁ ρ)
    (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hc : ∀ Z ⊆ collar B.D s d, ∀ x, ((observed B.D (relaxed b) Z x (d/2) k).card : ℝ) ≤ M)
    (ht : dist t s ≤ d) (ht' : t ∈ B.D.span) (hq : 0<qRay t) (hB : Convex ℝ B.D.box) :
    PolySize.localCount ((actualWeakBlocks B.guardData ht' hq hB).folded k).cell (d/2) M := by
  apply poly_count hc hM
  intro w y hy
  obtain ⟨hv,hw⟩ := (actual_folded_cell B.guardData ht' hq hB w y).mp hy
  refine ⟨History.run B.D w 0 (t,y),⟨?_,fun i => ⟨guard_relaxed _ _ _ (hw i),History.run_succ ..⟩⟩,rfl⟩
  intro i
  refine ⟨hv i,?_⟩
  rw [zero_run_lasts (s:=t) B.guardData w y i]
  exact ⟨hd,ht⟩

def polyPrice (B : Data η b X s₀ s₁ ρ) (k : ℕ) (E c d : ℝ) :=
  (E/c^2)^k * (2*(c*E)^k) *
    (2*(Fintype.card (Fin k → OpenMasks b) : ℝ)/(d/2)) * exp ((B.cone.K/(c/E-1))*(2*X))

set_option maxHeartbeats 640000 in
theorem uniform_price (B : Data η b X s₀ s₁ ρ)
    (he : 1<E) (hc : E^4<c) (hk : 0<k) (hsmall : (E/c^2)^k*(2*(c*E)^k)*E^k ≤ 1/2)
    (hd : 0 < d)
    (hCount : ∀ Z ⊆ collar B.D s d, ∀ x, ((observed B.D (relaxed b) Z x (d/2) k).card : ℝ) ≤ E^k)
    (ht : t ∈ B.D.span) (hq : 0<qRay t) (hdt : dist t s ≤ d)
    (hh : ∀ i : OpenMasks b, ∀ x ∈ closedBall (0:Plane) X,
      planarOK b (openChoice i) E c (η,t,x)) :
    idealArea B.D (physicalGuards η b openChoice) t = 0 ∨
      PolySize.gap (polyPrice B k E c d) ≤ idealArea B.D (physicalGuards η b openChoice) t := by
  have hE : 0<E := by linarith
  have hC : 0<c := lt_trans (by positivity) hc
  have hμ : 1<c/E := (one_lt_div hE).mpr
    ((le_self_pow₀ he.le (by decide : 4≠0)).trans_lt hc)
  have hv : Convex ℝ B.D.box := by rw [B.hBox]; exact convex_closedBall _ _
  have hfit : PolySize.fits (2*X) B.D.box := by
    intro x hx y hy
    rw [B.hBox,Metric.mem_closedBall] at hx hy
    rw [two_mul]
    exact (dist_triangle_right x y (0:Plane)).trans (add_le_add hx hy)
  have hcount := folded_local_count B (pow_nonneg hE.le k) hd.le hCount hdt ht hq hv
  have hb := axis_der_bounds B ht hC he hh
  have hdet (a : OpenMasks b) (x) (hx : x ∈ B.D.box) :
      c^2/E < (transverseD (idealPair b (openChoice a)) (η,t,x)).det :=
    (hh a x (by rwa [←B.hBox])).2.2.2
  obtain ⟨hL,hJ,hDist⟩ := actual_folded_block_estimates B.guardData ht hq hv
    (show 0≤c*E by positivity) (show 0≤E/c^2 by positivity) B.cone.hK hμ
    (fun a x hx y hy => (hb a x y hx hy).2) (fun a x hx y hy => (hb a x y hx hy).1)
    (fun a x hx => (lt_trans (by positivity) (hdet a x hx)).ne')
    (fun a x hx => det_hi hE hC (hdet a x hx))
    (fun a x hx y hy => log_idealDet_lip B ht a x y hx hy) k
  let S := (actualWeakBlocks B.guardData ht hq hv).folded k
  let H : PolySize.Bounds S :=
    ⟨d/2,E^k,(c*E)^k,(E/c^2)^k,B.cone.K/(c/E-1),2*X,
      by positivity, by positivity, by positivity, by positivity,
      div_nonneg B.cone.hK (sub_nonneg.mpr hμ.le),hfit,hcount,hL,hJ,hDist,hsmall⟩
  rw [←actual_folded_area B.guardData ht hq hv hk]
  exact PolySize.gap_of_bounds H (le_refl _)

theorem axis_of_few_words (B : Data η b X s₀ s₁ ρ)
    (he : 1<E) (hρ : E^5*ρ<1)
    (hs : s ∈ Ioo s₀ s₁) (hq₀ : 0<qRay s) (hc : E^4<c)
    (hh : ∀ᶠ t in 𝓝 s, ∀ i : OpenMasks b, ∀ x ∈ closedBall (0:Plane) X,
      planarOK b (openChoice i) E c (η,t,x))
    (hk : 0<k) (hsz : 49 ≤ E^k)
    (hfew : ∀ x ∈ B.D.box, ((pointWords B.D (relaxed b) k (0,s,x)).card : ℝ) ≤ E^k) :
    AxisData B.D B.cone (physicalGuards η b openChoice) (relaxed b) s := by
  have hE : 0<E := by linarith
  have hC : 0<c := lt_trans (by positivity) hc
  obtain ⟨hμ,hL,hA,hmesh,hsmall,hbd⟩ := slack_budget he hρ hc hsz
  have hs' : s ∈ B.D.span := by
    rw [B.hSpan]
    exact Ioo_subset_Icc_self hs
  refine ⟨k,E^k,c*E,c^2*E^4,E/c^2,hk,by positivity,hL,hA,by positivity,hmesh,
    by rwa [B.hrho],hfew,fun i x y hx hy => (axis_der_bounds B hs' hC he hh.self_of_nhds i x y hx hy).2,?_⟩
  have hsl : IsCompact (slab B.D) := by
    rw [slab,B.hSpan]; exact isCompact_Icc.prod (isCompact_Icc.prod B.D.compact)
  have hi (i) : ContinuousOn (History.image B.D i) (slab B.D) :=
    fun z hz => (B.cone.diff i z hz).continuousAt.continuousWithinAt
  obtain ⟨e,he',hcnt⟩ := fixed_square_count hsl hi (relaxed_closed b) (pow_nonneg hE.le k) hfew
  have hopen : ∀ᶠ t in 𝓝 s, t∈B.D.span ∧ 0<qRay t ∧ dist t s ≤ e ∧
      ∀ i : OpenMasks b, ∀ x ∈ closedBall (0:Plane) X,
        planarOK b (openChoice i) E c (η,t,x) := by
    have hsp : B.D.span ∈ 𝓝 s := by
      rw [B.hSpan]
      exact Icc_mem_nhds hs.1 hs.2
    have hq : ContinuousAt qRay s := by unfold qRay;fun_prop
    filter_upwards [hsp,hq.tendsto.eventually (Ioi_mem_nhds hq₀),
      Metric.closedBall_mem_nhds s he',hh] with t ht hp hd h
    exact ⟨ht,hp,hd,h⟩
  obtain ⟨d,hd,hU⟩ := Metric.mem_nhds_iff.mp hopen
  have hsub : Icc (s-d/2) (s+d/2) ⊆ ball s d := by
    rintro t ⟨h₁,h₂⟩
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hp : 0 ≤ polyPrice B k E c e := by unfold polyPrice;positivity
  refine ⟨d/2,PolySize.gap (polyPrice B k E c e),by positivity,PolySize.gap_pos hp,
    fun _ ht => (hU (hsub ht)).1,?_,?_⟩
  · intro t ht
    obtain ⟨ht',hq,hdist,h⟩ := hU (hsub ht)
    exact uniform_price B he hc hk hbd he' hcnt ht' hq hdist h
  · rintro t ht i ⟨r,u,x⟩ hv hr hu
    change r=0 at hr
    change u=t at hu
    subst r u
    rw [axis_det B i hv]
    have hx : x∈closedBall (0:Plane) X := B.hBox ▸ hv.2.2
    exact det_hi hE hC ((hU (hsub ht)).2.2.2 i x hx).2.2.2

#print axioms axis_of_few_words

end MAIS.CoinLine.ParityChart.CompactC3
end
