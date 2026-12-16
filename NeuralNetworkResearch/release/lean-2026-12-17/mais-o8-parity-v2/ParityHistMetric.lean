import ParityHistDet
/-! Uniform two-dimensional derivative bounds, first at step zero,
then on all the actual letters in a fixed-cost terminal window. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096
open scoped Classical


variable {b : OrthonormalBasis (Fin 3) ℝ E3} {E c η X s : ℝ}

def planarOK (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (E c : ℝ) (z : Box) : Prop :=
  0 < idealFirstRate b m z ∧ 0 < idealSecondRate b m z ∧
  ‖transverseD (idealPair b m) z - c • ContinuousLinearMap.id ℝ Plane‖ < c-c/E ∧
  c^2/E < (transverseD (idealPair b m) z).det

theorem planar_near {m : Choice} {z : Box} (hh : planarOK b m E c z) :
    ∀ᶠ w : ℝ × Box in 𝓝 (c,z), planarOK b m E w.1 w.2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh
  have c₁ : ContinuousAt (idealFirstRate b m) z :=
    (idealBranchRate_analytic b m 1 z).continuousAt
  have c₂ : ContinuousAt (idealSecondRate b m) z :=
    (idealBranchRate_analytic b Length827Bridge.full (-1) _).continuousAt.comp
      (idealHalf_analytic b m 1 h₁.ne').continuousAt
  have hD : ContDiffAt ℝ 1 (idealPair b m) z := (idealPair_analytic h₁.ne' h₂.ne').contDiffAt
  have hd := (hD.fderiv_right (m:=0) (by norm_num)).continuousAt
  have ht : ContinuousAt (transverseD (idealPair b m)) z := by
    rw [Metric.continuousAt_iff]
    intro e he
    obtain ⟨d,hd,h⟩ := Metric.continuousAt_iff.mp hd e he
    refine ⟨d,hd,?_⟩
    intro y hy
    rw [dist_eq_norm]
    exact (transverseD_norm_le _ _ _).trans_lt (by simpa only [dist_eq_norm] using h hy)
  have hf : ContinuousAt (fun w : ℝ × Box => w.1) (c,z) := continuousAt_fst
  have hs : ContinuousAt (fun w : ℝ × Box => w.2) (c,z) := continuousAt_snd
  have hu := ht.comp hs
  have hv : ContinuousAt (fun w : ℝ × Box => w.1 • ContinuousLinearMap.id ℝ Plane) (c,z) :=
    hf.smul continuousAt_const
  exact (tendsto_const_nhds.eventually_lt (c₁.comp hs).tendsto h₁).and
    ((tendsto_const_nhds.eventually_lt (c₂.comp hs).tendsto h₂).and
      (((hu.sub hv).norm.tendsto.eventually_lt (hf.sub (hf.div_const E)).tendsto h₃).and
        (((hf.pow 2).div_const E).tendsto.eventually_lt
          (ContinuousLinearMap.continuous_det.continuousAt.comp hu).tendsto h₄)))

theorem q_nonzero_window (h : s∈Icc sLo sHi) : 0<qRay s := by
  exact qBounds.1.trans_le ((le_of_eq qRay_sLo.symm).trans (qRay_mono_pos sLo_pos.le h.1))

theorem planar_start (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (h : s∈Icc sLo sHi) (x : Plane) (he : 1<E) :
    planarOK b m E (dilation s) (0,s,x) := by
  have hq := q_nonzero_window h
  have hl : 0<dilation s := inv_pos.mpr (sq_pos_of_pos hq)
  have hE : 0<E := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · rw [idealFirstRate,idealBranchRate_zero]; exact hq
  · rw [idealSecondRate_zero]; exact hq
  · rw [ideal_partial_affine b m hq.ne',← show dilation s = (qRay s ^2)⁻¹ from rfl,sub_self,norm_zero]
    exact sub_pos.mpr ((div_lt_iff₀ hE).mpr (lt_mul_of_one_lt_right hl he))
  · rw [ideal_partial_affine b m hq.ne',plane_scale_det]
    exact (div_lt_iff₀ hE).mpr (lt_mul_of_one_lt_right (sq_pos_of_pos hl) he)

theorem planar_uniform (b : OrthonormalBasis (Fin 3) ℝ E3) (X : ℝ) (he : 1<E) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ a : OpenMasks b, ∀ y ∈ Icc sLo sHi ×ˢ closedBall (0:Plane) X,
       planarOK b (openChoice a) E (dilation y.1) (η,y) := by
  apply Filter.eventually_all.mpr
  intro a
  apply (isCompact_Icc.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
  intro y hy
  have hd : ContinuousAt dilation y.1 := by
    unfold dilation
    exact (show ContinuousAt (fun s => (qRay s)^2) y.1 by unfold qRay; fun_prop).inv₀
      (pow_ne_zero 2 (q_nonzero_window hy.1).ne')
  have hc : ContinuousAt (fun w : Box => (dilation w.2.1,w)) (0,y) :=
    (hd.comp (f:=fun w : Box => w.2.1) (x:=(0,y)) (show ContinuousAt (fun w : Box => w.2.1) (0,y) by fun_prop)).prodMk continuousAt_id
  exact hc.tendsto.eventually (planar_near (planar_start b (openChoice a) hy.1 y.2 he))

theorem planar_window (b : OrthonormalBasis (Fin 3) ℝ E3) (X : ℝ) (he : 1<E) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ s ∈ Icc sLo sHi, ∀ᶠ t in 𝓝 s, ∀ a : OpenMasks b,
      ∀ x ∈ closedBall (0:Plane) X, planarOK b (openChoice a) E (dilation s) (η,t,x) := by
  filter_upwards [planar_uniform b X he] with η h s hs
  apply Filter.eventually_all.mpr
  intro a
  apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
  intro x hx
  have hc : ContinuousAt (fun y : Base => (dilation s,η,y)) (s,x) := by fun_prop
  exact hc.tendsto.eventually (planar_near (h a (s,x) ⟨hs,hx⟩))

#print axioms planar_near
#print axioms planar_window

end MAIS.CoinLine.ParityChart
end


/-! A single quantitative squeeze on all one-pair stretches and weights.
Only the derivative on the full original, fixed projective box enters. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096
open scoped Classical


variable {b : OrthonormalBasis (Fin 3) ℝ E3} {E c η X s m ρ : ℝ}

def idealDet (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (i : OpenMasks b) (s : ℝ) (x : Plane) :=
  (transverseD (idealPair b (openChoice i)) (η,s,x)).det

theorem log_idealDet_lip (B : PhysicalC3Data η b X m ρ) (hs : s∈B.D.span)
    (i : OpenMasks b) (x y : Plane) (hx : x∈B.D.box) (hy : y∈B.D.box) :
    abs (log |idealDet η b i s x| - log |idealDet η b i s y|) ≤ B.cone.K * dist x y := by
  have hz : (0,s,x) ∈ slab B.D := ⟨⟨le_rfl,B.D.hR.le⟩,hs,hx⟩
  have hw : (0,s,y) ∈ slab B.D := ⟨⟨le_rfl,B.D.hR.le⟩,hs,hy⟩
  have h := B.cone.lip i _ _ hz hw rfl 0 ⟨le_rfl,B.D.hR.le⟩ 0
    (small_zero (by simp))
  rw [axis_det B i hz,axis_det B i hw] at h
  rw [log_abs,log_abs]
  simpa [Prod.dist_eq,idealDet,dist_nonneg] using h

theorem det_hi (hE : 0 < E) (hc : 0 < c) {t : ℝ} (h : c^2 / E < t) : |t|⁻¹ ≤ E/c^2 := by
  have h₀ : 0 < c^2/E := by positivity
  rw [abs_of_pos (h₀.trans h)]
  exact (inv_anti₀ h₀ h.le).trans_eq (by rw [inv_div])

set_option maxHeartbeats 650000 in
theorem axis_der_bounds (B : PhysicalC3Data η b X m ρ)
    (hs : s∈B.D.span) (hc : 0<c) (he : 1<E)
    (hh : ∀ i : OpenMasks b, ∀ x ∈ closedBall (0:Plane) X,
      planarOK b (openChoice i) E c (η,s,x))
    (i : OpenMasks b) (x y : Plane) (hx : x ∈ B.D.box) (hy : y ∈ B.D.box) :
    c/E * dist x y ≤ dist (B.D.F i (0,s,x)) (B.D.F i (0,s,y)) ∧
    dist (B.D.F i (0,s,x)) (B.D.F i (0,s,y)) ≤ c*E * dist x y := by
  let f := fun z : Plane => B.D.F i (0,s,z)
  have hf (z) (hz : z ∈ B.D.box) : DifferentiableAt ℝ f z := by
    obtain ⟨_,h₁,_,h₂⟩ := B.guardData.rate i (0,s,z) ⟨⟨le_rfl,B.D.hR.le⟩,hs,hz⟩
    unfold f
    rw [B.hPlane]
    have hj : DifferentiableAt ℝ (fun w : Plane => ((0:ℝ),s,w)) z := by fun_prop
    have hh' := (pairPlane_analytic h₁.ne' h₂.ne').differentiableAt.comp z hj
    exact hh'
  have hd (z) (hz : z ∈ B.D.box) :
      ‖fderiv ℝ f z-c • ContinuousLinearMap.id ℝ Plane‖ ≤ c-c/E := by
    obtain ⟨h₁,h₂,hl,_⟩ := hh i z (B.hBox ▸ hz)
    obtain ⟨_,h₁',_,h₂'⟩ := B.guardData.rate i (0,s,z) ⟨⟨le_rfl,B.D.hR.le⟩,hs,hz⟩
    rw [←actual_ideal_transverse_eq B.guardData.eta_pos B.guardData.axis_basis _ s z h₁ h₂,
      transverseD_eq (pairPlane_analytic h₁'.ne' h₂'.ne').differentiableAt] at hl
    unfold f
    rw [B.hPlane]
    exact hl.le
  have hv : Convex ℝ B.D.box := by rw [B.hBox]; exact convex_closedBall _ _
  have hr (z) (hz : z ∈ B.D.box) (t) (ht : t ∈ B.D.box) :
      dist (affineResidual f c (0:Plane) z) (affineResidual f c (0:Plane) t) ≤
        (c-c/E)*dist z t := affine_residual_lip hv hf hd hz ht
  constructor
  · have ht := affine_lower_lip hc.le hr hx hy
    rw [sub_sub_cancel] at ht
    exact ht
  · have hE : 0<E := by linarith
    have hsum : c-c/E + c ≤ c*E := by
      have hp : 0 ≤ c * (E-1)^2 / E := by positivity
      field_simp at hp ⊢
      <;> nlinarith [sq_nonneg (E-1)]
    have h := norm_add_le (affineResidual f c (0:Plane) x-affineResidual f c 0 y) (c • (x-y))
    have h' : affineResidual f c (0:Plane) x-affineResidual f c 0 y+c • (x-y) = f x-f y := by
      simp only [affineResidual,smul_sub,add_zero]
      abel
    rw [h',norm_smul,Real.norm_eq_abs,abs_of_pos hc] at h
    have h1 := hr x hx y hy
    have h2 := mul_le_mul_of_nonneg_right hsum (show 0 ≤ dist x y from dist_nonneg)
    simp only [dist_eq_norm,add_mul] at h1 h2
    rw [dist_eq_norm,dist_eq_norm]
    exact h.trans ((add_le_add h1 le_rfl).trans h2)

#print axioms log_idealDet_lip
#print axioms axis_der_bounds

end MAIS.CoinLine.ParityChart
end

/-! One exponential slack E covers both the two-dimensional square count
and the codimension-one boundary cost. Use a fixed large block, no
n-dependent distortion constants. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096
open scoped Classical


theorem slack_choice {ρ : ℝ} (h : ρ<1) :
    ∃ E : ℝ, 1<E ∧ E^5*ρ<1 ∧ E^4 < (Qhi^2)⁻¹ := by
  have hq : 1 < (Qhi^2)⁻¹ := by norm_num [Qhi]
  have h₁ : ContinuousAt (fun E : ℝ => E^5 * ρ) 1 := by fun_prop
  have h₂ : ContinuousAt (fun E : ℝ => E^4) 1 := by fun_prop
  have ha : ∀ᶠ E in 𝓝 (1:ℝ), E^5*ρ < 1 ∧ E^4 < (Qhi^2)⁻¹ :=
    (h₁.tendsto.eventually_lt tendsto_const_nhds (by simpa using h)).and
      (h₂.tendsto.eventually_lt tendsto_const_nhds (by simpa using hq))
  obtain ⟨E,hE,hE'⟩ := ((ha.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ E in 𝓝[>] (1:ℝ), E ∈ Set.Ioi (1:ℝ))).exists
  exact ⟨E,hE',hE⟩

theorem slack_budget {ρ E c : ℝ} {k : ℕ}
    (he : 1<E) (hr : E^5*ρ<1) (hc : E^4<c) (hk : 49 ≤ E^k) :
    1<c/E ∧ 1 ≤ c*E ∧ 1 ≤ c^2*E^4 ∧
    E^k * (49*((c*E)^k)^2) ≤ (c^2*E^4)^k ∧
    (c^2*E^4)*(E/c^2)*ρ < 1 ∧ (E/c^2)^k*(2*(c*E)^k)*E^k ≤ 1/2 := by
  have hE : 0<E := by linarith
  have hc' : E<c := (le_self_pow₀ he.le (by decide : 4≠0)).trans_lt hc
  have hC : 1<c := he.trans hc'
  have hp : 0<c := by linarith
  refine ⟨(one_lt_div hE).mpr hc',one_le_mul_of_one_le_of_one_le hC.le he.le,
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC.le) (one_le_pow₀ he.le),?_,?_,?_⟩
  · calc
      _ ≤ E^k * (E^k*((c*E)^k)^2) := by gcongr
      _ = (c^2*E^4)^k := by rw [mul_pow,mul_pow,pow_right_comm c,pow_right_comm E]; ring
  · rw [show (c^2*E^4)*(E/c^2) = E^5 by field_simp]
    exact hr
  · have hrat : E/c^2*(c*E)*E ≤ E⁻¹ := by
      field_simp
      linarith
    calc
      _ = 2*(E/c^2*(c*E)*E)^k := by simp only [mul_pow]; ring
      _ ≤ 2*(E⁻¹)^k := by gcongr
      _ ≤ 1/2 := by
        rw [inv_pow,←div_eq_mul_inv]
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)

#print axioms slack_choice
#print axioms slack_budget

end MAIS.CoinLine.ParityChart
