module

public import ARealIndexLocal.ChartBasic
public import ARealIndexLocal.TransposeField
public import ARealIndexLocal.BoundaryCut

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadric.Input Filter Topology Set unitInterval
open MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩
variable (d : Input ℝ)

def restrictPotential (B : (ℝ × ℝ) → ℝ × ℝ × ℝ) (q : ℝ × ℝ) : ℝ :=
  d.potential (B q).1 (B q).2.1 (B q).2.2

def chartCoordinates (B : (ℝ × ℝ) → ℝ × ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((B q).1,(B q).2.2)

def chartLift (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (q.1,d.wChart q.1 q.2,q.2)

def psiPair (q : ℝ × ℝ) := d.psi q.1 q.2

theorem restrictPotential_smooth (B : (ℝ × ℝ) → ℝ × ℝ × ℝ) (p : ℝ × ℝ)
    (hB : ContDiffAt ℝ 2 B p) : ContDiffAt ℝ 2 (restrictPotential d B) p := by
  unfold restrictPotential potential quart cubic quadratic linear
  fun_prop

theorem chartLift_smooth (p : ℝ × ℝ) (hu : p.1≠0) : ContDiffAt ℝ 2 (chartLift d) p := by
  have h : 2*p.1≠0 := mul_ne_zero (by norm_num) hu
  unfold chartLift wChart conic
  fun_prop (disch := assumption)

theorem psiPair_smooth (p : ℝ × ℝ) (hu : p.1≠0) : ContDiffAt ℝ 2 (psiPair d) p :=
  restrictPotential_smooth d (chartLift d) p (chartLift_smooth d p hu)

theorem chartField_is_gradient (p : ℝ × ℝ) (hu : p.1≠0) :
    planeField (psiPair d) p=chartField d p := by
  rcases p with ⟨u,l⟩
  let H := fderiv ℝ (psiPair d) (u,l)
  have h := ((psiPair_smooth d (u,l) hu).differentiableAt (by norm_num)).hasFDerivAt
  have h₁ := h.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u l))
  have h₂ := h.comp_hasDerivAt l ((hasDerivAt_const l u).prodMk (hasDerivAt_id l))
  have he₁ : (H (1,0))=d.ru u l := h₁.unique (d.psi_u hu l)
  have he₂ : (H (0,1))=d.rl u l := h₂.unique (d.psi_l u l)
  exact Prod.ext he₁ he₂

theorem chartLift_coordinates (B : (ℝ × ℝ) → ℝ × ℝ × ℝ) (q : ℝ × ℝ)
    (hu : (B q).1≠0) (hs : d.constraint (B q).1 (B q).2.1 (B q).2.2=0) :
    chartLift d (chartCoordinates B q)=B q := by
  have hw := (d.chart_iff hu).mp hs
  exact Prod.ext rfl (Prod.ext hw.symm rfl)

theorem chartCoordinates_smooth (B : (ℝ × ℝ) → ℝ × ℝ × ℝ) (p : ℝ × ℝ)
    (h : ContDiffAt ℝ 2 B p) : ContDiffAt ℝ 2 (chartCoordinates B) p :=
  h.fst.prodMk h.snd.snd

/-- Actual restricted potential in any legitimate local parameterization of the
    same original surface. This theorem consumes the true chart Hessian value,
    whose nonvanishing is certified separately by Regular. -/
theorem restricted_actual_derivative (B : (ℝ × ℝ) → ℝ × ℝ × ℝ)
    (C : (ℝ × ℝ × ℝ) → ℝ × ℝ) (p : ℝ × ℝ)
    (hB : ContDiffAt ℝ 2 B p) (hC : DifferentiableAt ℝ C (B p))
    (hs : ∀ᶠ q in 𝓝 p, d.constraint (B q).1 (B q).2.1 (B q).2.2=0)
    (hleft : ∀ᶠ q in 𝓝 p, C (B q)=q)
    (hu : (B p).1≠0)
    (hzero : chartField d (chartCoordinates B p)=0)
    (hH : d.hessian (B p).1 (B p).2.2≠0) :
    ∃ a b c e : ℝ, HasFDerivAt (planeField (restrictPotential d B)) (lin2 a b c e) p ∧
      det2 a b c e≠0 ∧ (0<det2 a b c e ↔ 0<d.hessian (B p).1 (B p).2.2) ∧
      planeField (restrictPotential d B) p=0 := by
  let F := chartCoordinates B
  let W := chartField d
  let G := psiPair d
  let V := planeField (restrictPotential d B)
  let inv := C ∘ chartLift d
  have hF : ContDiffAt ℝ 2 F p := chartCoordinates_smooth B p hB
  have huNear : ∀ᶠ q in 𝓝 p, (B q).1≠0 := hB.continuousAt.fst.eventually_ne hu
  have hLift : ∀ᶠ q in 𝓝 p, chartLift d (F q)=B q := by
    filter_upwards [huNear,hs] with q huq hsq
    exact chartLift_coordinates d B q huq hsq
  have hInv : DifferentiableAt ℝ inv (F p) := by
    have hEq : chartLift d (F p)=B p := hLift.self_of_nhds
    have hd : DifferentiableAt ℝ (chartLift d) (F p) := (chartLift_smooth d _ hu).differentiableAt (by norm_num)
    have hc : DifferentiableAt ℝ C (chartLift d (F p)) := hEq.symm ▸ hC
    exact hc.comp (F p) hd
  have hleft' : ∀ᶠ q in 𝓝 p, inv (F q)=q := by
    filter_upwards [hLift,hleft] with q hq hqc
    change C (chartLift d (F q))=q
    rw [hq,hqc]
  have hFd := hF.differentiableAt (by norm_num)
  let a := m11 (fderiv ℝ F p)
  let b := m12 (fderiv ℝ F p)
  let c := m21 (fderiv ℝ F p)
  let e := m22 (fderiv ℝ F p)
  have hJ : det2 a b c e≠0 := derivative_det_ne F inv p hFd hInv hleft'
  have hFder : HasFDerivAt F (lin2 a b c e) p := by
    have H := hFd.hasFDerivAt
    rw [clm_lin2 (fderiv ℝ F p)] at H
    exact H
  have hpot : restrictPotential d B =ᶠ[𝓝 p] G ∘ F := by
    filter_upwards [hLift] with q hq
    change restrictPotential d B q=restrictPotential d (chartLift d) (F q)
    unfold restrictPotential
    rw [hq]
  have hBnear : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 B q := hB.eventually (by norm_num)
  have hVeq : V =ᶠ[𝓝 p] (fun q => transpose2 (fderiv ℝ F q) (W (F q))) := by
    filter_upwards [hpot.eventuallyEq_nhds,hBnear,huNear] with q hq hBq huq
    have hFq := (chartCoordinates_smooth B q hBq).differentiableAt (by norm_num)
    have hGq := (psiPair_smooth d (F q) huq).differentiableAt (by norm_num)
    change planeField (restrictPotential d B) q=transpose2 (fderiv ℝ F q) (W (F q))
    rw [planeField, hq.fderiv_eq,←planeField,
      pullback_grad_value F G q hFq hGq]
    exact congrArg (transpose2 (fderiv ℝ F q)) (chartField_is_gradient d (F q) huq)
  let A := deriv (fun u => d.ru u (B p).2.2) (B p).1
  let E := deriv (d.ru (B p).1) (B p).2.2
  let G₁ := deriv (fun u => d.rl u (B p).2.2) (B p).1
  let G₂ := deriv (d.rl (B p).1) (B p).2.2
  have hder : HasFDerivAt W (lin2 A E G₁ G₂) (F p) := chartMatrix_deriv d _ _ hu
  have ht : transpose2 (fderiv ℝ F p)=lin2 a c b e := by
    rw [hFder.fderiv]
    simp [transpose2,m11,m12,m21,m22,lin2_apply]
  have hdif : DifferentiableAt ℝ (fun q=>fderiv ℝ F q) p :=
    (hF.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have HD := pulled_derivative W F (fun q => transpose2 (fderiv ℝ F q)) p
    a b c e A E G₁ G₂ hder hFder (transpose_differentiable _ p hdif) ht hzero
  have hV := HD.congr_of_eventuallyEq hVeq
  let a' := a*(A*a+E*c)+c*(G₁*a+G₂*c)
  let b' := a*(A*b+E*e)+c*(G₁*b+G₂*e)
  let c' := b*(A*a+E*c)+e*(G₁*a+G₂*c)
  let e' := b*(A*b+E*e)+e*(G₁*b+G₂*e)
  have hD : det2 a' b' c' e'≠0 := by
    rw [det2_congr]
    exact mul_ne_zero (pow_ne_zero _ hJ) hH
  have hsign : 0<det2 a' b' c' e' ↔ 0<d.hessian (B p).1 (B p).2.2 :=
    det2_congr_sign a b c e A E G₁ G₂ hJ
  have hVz : V p=0 := by
    rw [hVeq.self_of_nhds]
    change transpose2 (fderiv ℝ F p) (W (F p))=0
    have hzz : W (F p)=0 := hzero
    rw [hzz,map_zero]
  exact ⟨a',b',c',e',hV,hD,hsign,hVz⟩

theorem restricted_actual_local_index (B : (ℝ × ℝ) → ℝ × ℝ × ℝ)
    (C : (ℝ × ℝ × ℝ) → ℝ × ℝ) (p : ℝ × ℝ)
    (hB : ContDiffAt ℝ 2 B p) (hC : DifferentiableAt ℝ C (B p))
    (hs : ∀ᶠ q in 𝓝 p, d.constraint (B q).1 (B q).2.1 (B q).2.2=0)
    (hleft : ∀ᶠ q in 𝓝 p, C (B q)=q)
    (hu : (B p).1≠0)
    (hzero : chartField d (chartCoordinates B p)=0)
    (hH : d.hessian (B p).1 (B p).2.2≠0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ r : ℝ, 0<r → r<δ →
      ∃ (hc : Continuous (localMapVector (planeField (restrictPotential d B)) p r))
        (hn : ∀ t, localMapVector (planeField (restrictPotential d B)) p r t≠0),
        loopWinding (pairLoop _ hc hn (localMapVector_closed _ p r)) =
          (if 0<d.hessian (B p).1 (B p).2.2 then 1 else -1) := by
  obtain ⟨a,b,c,e,hder,hD,hsg,hz⟩ := restricted_actual_derivative d B C p hB hC hs hleft hu hzero hH
  have hcont : ∀ᶠ q in 𝓝 p, ContinuousAt (planeField (restrictPotential d B)) q :=
    (hB.eventually (by norm_num)).mono fun q hq => planeField_contAt _ _ (restrictPotential_smooth d B q hq)
  obtain ⟨ρ,hρ,Hρ⟩ := Metric.eventually_nhds_iff.mp hcont
  have Hcont : ∀ q, ‖q-p‖<ρ → ContinuousAt (planeField (restrictPotential d B)) q :=
    fun q h => Hρ (by simpa only [dist_eq_norm] using h)
  have H := local_map_winding _ p a b c e hD hz hder ρ hρ Hcont
  simpa only [hsg] using H

end
end MultiplicationBudget.ARealIndexLocal
