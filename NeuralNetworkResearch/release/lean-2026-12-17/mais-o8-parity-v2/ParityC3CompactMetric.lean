import ParityC3CompactData

noncomputable section
namespace MAIS.CoinLine.ParityChart.CompactC3
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.ParityChart MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096

variable {b : OrthonormalBasis (Fin 3) ℝ E3} {E c η X s s₀ s₁ ρ t d M : ℝ} {k : ℕ}
theorem planar_start (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (hq : 0<qRay s) (x : Plane) (he : 1<E) :
    planarOK b m E (dilation s) (0,s,x) := by
  have hl : 0<dilation s := inv_pos.mpr (sq_pos_of_pos hq)
  have hE : 0<E := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · rw [idealFirstRate,idealBranchRate_zero]; exact hq
  · rw [idealSecondRate_zero]; exact hq
  · rw [ideal_partial_affine b m hq.ne',← show dilation s = (qRay s ^2)⁻¹ from rfl,sub_self,norm_zero]
    exact sub_pos.mpr ((div_lt_iff₀ hE).mpr (lt_mul_of_one_lt_right hl he))
  · rw [ideal_partial_affine b m hq.ne',plane_scale_det]
    exact (div_lt_iff₀ hE).mpr (lt_mul_of_one_lt_right (sq_pos_of_pos hl) he)

theorem planar_uniform (b : OrthonormalBasis (Fin 3) ℝ E3) (X : ℝ) {T : Set ℝ} (hcT : IsCompact T) (hq : ∀ s ∈ T, 0<qRay s) (he : 1<E) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ a : OpenMasks b, ∀ y ∈ T ×ˢ closedBall (0:Plane) X,
       planarOK b (openChoice a) E (dilation y.1) (η,y) := by
  apply Filter.eventually_all.mpr
  intro a
  apply (hcT.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
  intro y hy
  have hd : ContinuousAt dilation y.1 := by
    unfold dilation
    exact (show ContinuousAt (fun s => (qRay s)^2) y.1 by unfold qRay; fun_prop).inv₀
      (pow_ne_zero 2 (hq y.1 hy.1).ne')
  have hc : ContinuousAt (fun w : Box => (dilation w.2.1,w)) (0,y) :=
    (hd.comp (f:=fun w : Box => w.2.1) (x:=(0,y)) (show ContinuousAt (fun w : Box => w.2.1) (0,y) by fun_prop)).prodMk continuousAt_id
  exact hc.tendsto.eventually (planar_near (planar_start b (openChoice a) (hq y.1 hy.1) y.2 he))

theorem planar_window (b : OrthonormalBasis (Fin 3) ℝ E3) (X : ℝ) {T : Set ℝ} (hcT : IsCompact T) (hq : ∀ s ∈ T, 0<qRay s) (he : 1<E) :
    ∀ᶠ η in 𝓝 (0:ℝ), ∀ s ∈ T, ∀ᶠ t in 𝓝 s, ∀ a : OpenMasks b,
      ∀ x ∈ closedBall (0:Plane) X, planarOK b (openChoice a) E (dilation s) (η,t,x) := by
  filter_upwards [planar_uniform b X hcT hq he] with η h s hs
  apply Filter.eventually_all.mpr
  intro a
  apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
  intro x hx
  have hc : ContinuousAt (fun y : Base => (dilation s,η,y)) (s,x) := by fun_prop
  exact hc.tendsto.eventually (planar_near (h a (s,x) ⟨hs,hx⟩))

theorem axis_det {η X s₀ s₁ ρ : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    (B : Data η b X s₀ s₁ ρ) (i : OpenMasks b) {s : ℝ} {x : Plane}
    (hz : (0,s,x) ∈ slab B.D) :
    (base (B.cone.P i (0,s,x)) 0).det =
      (transverseD (idealPair b (openChoice i)) (η,s,x)).det := by
  obtain ⟨_,h₀,_,h₁⟩ := B.guardData.rate i _ hz
  have he₀ := h₀
  have he₁ := h₁
  rw [idealRate_eq B.guardData.eta_pos B.guardData.axis_basis] at he₀
  rw [orthoStep_zero B.guardData.eta_pos B.guardData.axis_basis,
    idealRate_eq B.guardData.eta_pos B.guardData.axis_basis] at he₁
  rw [B.hDeriv,←actual_ideal_transverse_eq B.guardData.eta_pos B.guardData.axis_basis
    (openChoice i) s x he₀ he₁]
  apply base_triangular_det
  · intro v
    change (fderiv ℝ (orthoPair η b (openChoice i)) (0,s,x) (0,v)).2.1 = _
    rw [physical_pair_derivative h₀.ne' h₁.ne']
    simp
  · intro v
    change (fderiv ℝ (orthoPair η b (openChoice i)) (0,s,x) (0,0,v)).2.2 = _
    rw [physical_pair_derivative h₀.ne' h₁.ne']
    rfl

theorem log_idealDet_lip (B : Data η b X s₀ s₁ ρ) (hs : s∈B.D.span)
    (i : OpenMasks b) (x y : Plane) (hx : x∈B.D.box) (hy : y∈B.D.box) :
    abs (log |idealDet η b i s x| - log |idealDet η b i s y|) ≤ B.cone.K * dist x y := by
  have hz : (0,s,x) ∈ slab B.D := ⟨⟨le_rfl,B.D.hR.le⟩,hs,hx⟩
  have hw : (0,s,y) ∈ slab B.D := ⟨⟨le_rfl,B.D.hR.le⟩,hs,hy⟩
  have h := B.cone.lip i _ _ hz hw rfl 0 ⟨le_rfl,B.D.hR.le⟩ 0
    (small_zero (by simp))
  rw [axis_det B i hz,axis_det B i hw] at h
  rw [log_abs,log_abs]
  simpa [Prod.dist_eq,idealDet,dist_nonneg] using h

set_option maxHeartbeats 650000 in
theorem axis_der_bounds (B : Data η b X s₀ s₁ ρ)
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

theorem slack_choice {ρ c : ℝ} (h : ρ<1) (hq : 1<c) :
    ∃ E : ℝ, 1<E ∧ E^5*ρ<1 ∧ E^4 < c := by
  have h₁ : ContinuousAt (fun E : ℝ => E^5 * ρ) 1 := by fun_prop
  have h₂ : ContinuousAt (fun E : ℝ => E^4) 1 := by fun_prop
  have ha : ∀ᶠ E in 𝓝 (1:ℝ), E^5*ρ < 1 ∧ E^4 < c :=
    (h₁.tendsto.eventually_lt tendsto_const_nhds (by simpa using h)).and
      (h₂.tendsto.eventually_lt tendsto_const_nhds (by simpa using hq))
  obtain ⟨E,hE,hE'⟩ := ((ha.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ E in 𝓝[>] (1:ℝ), E ∈ Set.Ioi (1:ℝ))).exists
  exact ⟨E,hE',hE⟩

#print axioms planar_window
#print axioms axis_det
#print axioms axis_der_bounds

end MAIS.CoinLine.ParityChart.CompactC3
end
