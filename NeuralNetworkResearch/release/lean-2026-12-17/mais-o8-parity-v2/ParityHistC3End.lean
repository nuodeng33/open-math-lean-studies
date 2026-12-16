import ParityHistRelax
import ParityChartPolyTrail
import ParityHistMetric
import ParityChartPolyEstimates
import ParityPolyGap
/-! Use the same pointwise multiplicity lemma for every neighboring
longitudinal parameter and for the actual closed C.5 letters. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096
open scoped Classical


variable {b : OrthonormalBasis (Fin 3) ℝ E3} {E c η X s m ρ t d M : ℝ} {k : ℕ}

theorem guard_relaxed (b : OrthonormalBasis (Fin 3) ℝ E3)
    (a : OpenMasks b) (z : History.Row) (hz : weakGuard b (openChoice a) z.2.2) :
    relaxed b a z := by
  intro i hi
  have h := ((weakGuard_iff _ _ _).mp hz).1 i hi
  rw [planarGate_apply] at h
  constructor
  · intro hp; simpa [guardSign,hp] using h
  · intro hp; simpa [guardSign,hp] using h

theorem folded_local_count (B : PhysicalC3Data η b X m ρ)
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

#print axioms folded_local_count

end MAIS.CoinLine.ParityChart
end
/-! The original block at every parameter in one window has the same
four geometric cost coefficients. In particular the lower area gap is
uniform in that parameter and does not vary with the survivor. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096
open scoped Classical


variable {b : OrthonormalBasis (Fin 3) ℝ E3} {E c η X s m ρ t d M : ℝ} {k : ℕ}

def polyPrice (B : PhysicalC3Data η b X m ρ) (k : ℕ) (E c d : ℝ) :=
  (E/c^2)^k * (2*(c*E)^k) *
    (2*(Fintype.card (Fin k → OpenMasks b) : ℝ)/(d/2)) * exp ((B.cone.K/(c/E-1))*(2*X))

set_option maxHeartbeats 640000 in
theorem uniform_price (B : PhysicalC3Data η b X m ρ)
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

#print axioms uniform_price

end MAIS.CoinLine.ParityChart
end
/-! For arbitrary data passing the original small-step setup, the *only*
remaining dynamical input on the C.3 side is weak pointwise multiplicity
on finite zero-amplitude blocks. The other paper input is NoSingle. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096
open scoped Classical


variable {b : OrthonormalBasis (Fin 3) ℝ E3} {E c η X s m ρ t d M : ℝ} {k : ℕ}

theorem dilation_lower {s : ℝ} (hs : s ∈ Icc sLo sHi) :
    (Qhi^2)⁻¹ ≤ dilation s := by
  have hq := q_nonzero_window hs
  have hh : qRay s ≤ Qhi := (qRay_mono_pos (sLo_pos.le.trans hs.1) hs.2).trans_eq qRay_sHi
  apply inv_anti₀ (sq_pos_of_pos hq)
  exact pow_le_pow_left₀ hq.le hh 2

set_option maxHeartbeats 720000 in
theorem axis_of_few_words (B : PhysicalC3Data η b X m ρ)
    (hm : 0<m) (he : 1<E) (hρ : E^5*ρ<1)
    (hs : s ∈ Icc sLo sHi) (hc : E^4<c)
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
    exact ⟨(sub_le_self _ hm.le).trans hs.1,hs.2.trans (le_add_of_nonneg_right hm.le)⟩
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
      exact Icc_mem_nhds ((sub_lt_self _ hm).trans_le hs.1) (hs.2.trans_lt (lt_add_of_pos_right _ hm))
    have hq : ContinuousAt qRay s := by unfold qRay;fun_prop
    filter_upwards [hsp,hq.tendsto.eventually (Ioi_mem_nhds (q_nonzero_window hs)),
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

def FewWords : Prop :=
  ∀ (b : OrthonormalBasis (Fin 3) ℝ E3), b 0 = unitAxis →
  ∀ X m ρ E : ℝ, 0<m → m<sLo → transverseBound≤X → 0≤ρ → ρ<1 → 1<E →
  ∀ᶠ η in 𝓝 (0:ℝ), 0<η → ∀ B : PhysicalC3Data η b X m ρ, ∀ s∈Icc sLo sHi,
    ∃ k : ℕ, 0<k ∧ 49 ≤ E^k ∧
      ∀ x ∈ B.D.box, ((pointWords B.D (relaxed b) k (0,s,x)).card : ℝ) ≤ E^k

theorem pointwise_of_few_words (h : FewWords) : PointwiseQuestion := by
  intro b hb X m ρ hm hm' hx hr hr'
  obtain ⟨E,he,hρ,hhi⟩ := slack_choice hr'
  filter_upwards [h b hb X m ρ E hm hm' hx hr hr' he,planar_window b X he] with
    η h₁ hw he' B s hs
  obtain ⟨k,hk,he'',hfew⟩ := h₁ he' B s hs
  exact axis_of_few_words B hm he hρ hs (hhi.trans_le (dilation_lower hs)) (hw s hs) hk he'' hfew

theorem paper_of_few_words_and_single (h : FewWords)
    (hr : ∀ᶠ η in 𝓝 (0:ℝ), 0 < η → NoSingle η) : PaperStatement :=
  paper_of_pointwise_and_single (pointwise_of_few_words h) hr

#print axioms axis_of_few_words
#print axioms paper_of_few_words_and_single

end MAIS.CoinLine.ParityChart
