import O92Avoid
import O92Gaussian
import O92Strict
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! # MAIS-O92: from the actual Gaussian law to continuous gradient flows
A bad initial condition means that *some* forward solution converges to
a uniform point with a varying input. Thus no measurability of the limiting
parameter or of a selected solution, and no global-existence hypothesis,
is required in order to rule out this event almost surely. -/

open ProbabilityTheory MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal
namespace O92
noncomputable section

private theorem real_pi_ac (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (m : ℕ) : (Measure.pi fun _ : Fin m => μ) ≪ volume := by
  induction m with
  | zero => rw [Measure.pi_of_empty,Measure.volume_pi_eq_dirac]
  | succ m h =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
    have h1 : MeasurePreserving e (Measure.pi fun _ : Fin (m+1) => μ)
        (μ.prod (Measure.pi fun _ : Fin m => μ)) := measurePreserving_piFinSuccAbove (fun _ => μ) 0
    have h2 : MeasurePreserving e volume ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have hh := e.symm.measurableEmbedding.absolutelyContinuous_map (hμ.prod h)
    rw [(MeasurePreserving.symm e h1).map_eq,(MeasurePreserving.symm e h2).map_eq] at hh
    exact hh

theorem pi_ac (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ ≪ volume)
    (ι : Type*) [Fintype ι] : (Measure.pi fun _ : ι => μ) ≪ volume := by
  let e := (Fintype.equivFin ι).symm
  have h := (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e).measurableEmbedding
    |>.absolutelyContinuous_map (real_pi_ac μ hμ (Fintype.card ι))
  rw [(measurePreserving_piCongrLeft (fun _ : ι => μ) e).map_eq,
    (volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e).map_eq] at h
  exact h

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L : E → ℝ}

/-- The negative Euclidean gradient, via the real Riesz isometry. -/
def descentField (L : E → ℝ) (x : E) := -gradient L x

private def R (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    (E →L[ℝ] ℝ) →L[ℝ] E :=
  (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem smooth_field (h : ContDiff ℝ 2 L) : ContDiff ℝ 1 (descentField L) :=
  ((R E).contDiff.comp (h.fderiv_right (by norm_num))).neg

theorem expands {p : E} (h : ContDiff ℝ 2 L)
    (hneg : ∃ w : E, fderiv ℝ (fderiv ℝ L) p w w < 0) : Avoid.Expands (descentField L) p := by
  let A := -((R E).comp (fderiv ℝ (fderiv ℝ L) p))
  have he : HasFDerivAt (descentField L) A p :=
    ((R E).hasFDerivAt.comp p (((h.fderiv_right (m:=1) (by norm_num)).differentiable
      le_rfl p).hasFDerivAt)).neg
  have hs := (smooth_field h).hasStrictFDerivAt (x:=p) le_rfl
  rw [he.fderiv] at hs
  have hi (u v : E) : ⟪A u,v⟫ = -fderiv ℝ (fderiv ℝ L) p u v := by
    change ⟪-((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ L) p u)),v⟫ = _
    rw [inner_neg_left,toDual_symm_apply]
  obtain ⟨w,hw⟩ := hneg
  refine ⟨A,hs,?_,w,by rw [hi]; exact neg_pos.mpr hw⟩
  intro u v
  rw [real_inner_comm (A v) u,hi,hi,h.contDiffAt.isSymmSndFDerivAt (x:=p) (by simp) u v]

end

open Death
variable {G : Type*} [Fintype G] [AddGroup G] {τ β : ℝ}

omit [AddGroup G] in
theorem gaussian_ac (hτ : 0 < τ) {S : Set (Param G)} (hn : Avoid.H (Param G) S = 0) :
    law G τ (init ⁻¹' S) = 0 := by
  have hi : (⟨τ^2,sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have he : τ^2 = 0 := congrArg (fun t : ℝ≥0 => (t:ℝ)) h
    nlinarith
  apply pi_ac (gauss τ) (gaussianReal_absolutelyContinuous 0 hi) (Fin 3 × G)
  apply (PiLp.volume_preserving_toLp (Fin 3 × G)).preimage_null
  exact Measure.absolutelyContinuous_isAddHaarMeasure volume (Avoid.H (Param G)) hn

/-- Gaussian probability zero of convergence to any finite uniform point
with a nonconstant input. This implies the stationary-subclass claim as is. -/
theorem gaussian_mixed_null (G : Type*) [Fintype G] [AddGroup G]
    (hβ : 0 < β) (hτ : 0 < τ) :
    law G τ {x | ∃ γ : ℝ → Param G, γ 0 = init x ∧
      ContinuousOn γ (Ici 0) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt γ (-gradient (loss β) (γ t)) t) ∧
      ∃ p : Param G, Uniform β p ∧ Mixed p ∧ Tendsto γ atTop (𝓝 p)} = 0 := by
  have hn := Avoid.avoid (smooth_field (smooth (G:=G) β))
  refine measure_mono_null ?_ (gaussian_ac hτ hn)
  rintro _ ⟨γ,h0,hc,hd,p,hu,hm,hlim⟩
  exact ⟨γ,⟨hc,hd⟩,h0,p,expands (smooth β) (negative_curvature hβ hu hm),hlim⟩

/-- The main-body statements combined, with the linked ReLU estimate. -/
theorem issue68 (G : Type*) [Fintype G] [AddGroup G] [Nontrivial G]
    (hβ : 0 < β) (hτ : 0 < τ) :
    (∀ p : Param G, Uniform β p ↔ ConstOut p) ∧
    (∀ p : Param G, Uniform β p → Mixed p →
      ∃ r : Param G, fderiv ℝ (fderiv ℝ (loss β)) p r r < 0) ∧
    (∀ p : Param G, Uniform β p → ¬ IsLocalMin (loss β) p) ∧
    (law G τ {x | ∃ γ : ℝ → Param G, γ 0 = init x ∧
      ContinuousOn γ (Ici 0) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt γ (-gradient (loss β) (γ t)) t) ∧
      ∃ p : Param G, Uniform β p ∧ Mixed p ∧ Tendsto γ atTop (𝓝 p)} = 0) ∧
    (∀ γ : Sample G → ℝ → Param G, (∀ x ∈ activity G, γ x 0 = init x ∧ Flow full (γ x)) →
      0 < law G τ (activity G) ∧ 0 < lower (Fintype.card G) τ ∧
      lower (Fintype.card G) τ ≤ law G τ (activity G ∩ {x | Dies (γ x)}) / law G τ (activity G)) :=
  ⟨uniform_iff hβ,fun _ => negative_curvature hβ,fun _ => uniform_not_min hβ,
    gaussian_mixed_null G hβ hτ,conditional hτ⟩

end
end O92
#print axioms O92.gaussian_mixed_null
#print axioms O92.issue68
