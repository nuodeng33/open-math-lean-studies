import MixedCubic

/-! First-order output along a signed ray and the same-fold test
using the odd cubic observation and the reciprocal-position product. -/
namespace MF25.RayJet
open Filter Topology Set MF25.NILWitness
noncomputable section
set_option maxHeartbeats 900000

variable {X Y S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup S] [NormedSpace ℝ S]
    {x k : X} {σ : X →L[ℝ] ℝ} {F : X → Y} {G : X → S}
    {Z : ℝ → X} {v : Y} {L : Y →L[ℝ] X}

theorem third_ne_germ {f g : ℝ → S} (af : AnalyticAt ℝ f 0) (ag : AnalyticAt ℝ g 0)
    (ne : third f ≠ third g) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≠ g t := by
  apply Filter.Eventually.filter_mono (nhdsGT_le_nhdsNE 0)
  apply (af.eventually_eq_or_eventually_ne ag).resolve_left
  intro e
  have eq : f =ᶠ[𝓝 (0:ℝ)] g := e
  exact ne eq.deriv.deriv.deriv_eq

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace S]

theorem kernel_speed_ne (hz : AnalyticAt ℝ Z 0) (z0 : Z 0 = x)
    (hf : AnalyticAt ℝ F x) (dk : fderiv ℝ F x k = 0) (sk : σ k = 1)
    (inv : Function.LeftInverse L (aug F x k σ))
    (h : F ∘ Z =ᶠ[𝓝 (0:ℝ)] fun t => F x + t^2 • v)
    (nv : σ (L v) ≠ 0) : σ (deriv Z 0) ≠ 0 := by
  obtain ⟨_,_,he⟩ := jet_lift hz z0 hf dk sk inv h
  intro e
  exact nv (by rw [he,e]; norm_num)

theorem mixed_position (hz : AnalyticAt ℝ Z 0) (z0 : Z 0 = x)
    (hf : AnalyticAt ℝ F x) (dk : fderiv ℝ F x k = 0) (sk : σ k = 1)
    (inv : Function.LeftInverse L (aug F x k σ))
    (h : F ∘ Z =ᶠ[𝓝 (0:ℝ)] fun t => F x + t^2 • v)
    (nv : σ (L v) ≠ 0) (π : X →L[ℝ] ℝ) (pk : π k ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), π (Z t) ≠ 0 := by
  have nz := kernel_speed_ne hz z0 hf dk sk inv h nv
  have d := (jet_lift hz z0 hf dk sk inv h).1
  have ne : deriv (π ∘ Z) 0 ≠ 0 := by
    rw [(π.hasFDerivAt.comp_hasDerivAt 0 hz.differentiableAt.hasDerivAt).deriv,
        d,map_smul,smul_eq_mul]
    exact mul_ne_zero nz pk
  apply Filter.Eventually.filter_mono (nhdsGT_le_nhdsNE 0)
  apply (((π.analyticAt _).comp hz).eventually_eq_or_eventually_ne
    (analyticAt_const (v := (0:ℝ)))).resolve_left
  intro e
  have eq : π ∘ Z =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℝ) := e
  exact ne (eq.deriv_eq.trans (hasDerivAt_const _ _).deriv)

theorem mixed_pair_ray {U B : Bool → ℝ → X}
    (hu : ∀ i, AnalyticAt ℝ (U i) 0) (u0 : ∀ i, U i 0 = x)
    (opp : deriv (U false) 0 = -deriv (U true) 0)
    (he : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), U i t = B i (t^2))
    (hf : AnalyticAt ℝ F x) (dk : fderiv ℝ F x k = 0) (sk : σ k = 1)
    (inv : Function.LeftInverse L (aug F x k σ))
    (h : ∀ i, F ∘ U i =ᶠ[𝓝 (0:ℝ)] fun t => F x + t^2 • v)
    (nv : σ (L v) ≠ 0) (π : X →L[ℝ] ℝ) (pk : π k ≠ 0)
    (hg : AnalyticAt ℝ G x) (gk : fderiv ℝ G x k = 0)
    (no : odd F G x k σ L v ≠ 0) :
    (∀ i, Tendsto (fun t : ℝ => t⁻¹ • (G (B i t)-G x)) (𝓝[>] 0) (𝓝 (aug G x k σ (L v)))) ∧
    (∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), π (B i t) ≠ 0) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), G (B false t) ≠ G (B true t)) := by
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · apply mixed_speed (hu i) (u0 i) hf dk sk inv (h i) hg gk (g := G ∘ B i)
    filter_upwards [he i] with t e
    exact congrArg G e.symm
  · apply sqrt_eventually_right
    filter_upwards [he i,mixed_position (hu i) (u0 i) hf dk sk inv (h i) nv π pk] with t e ne
    rwa [←e]
  have ne : third (G ∘ U false) ≠ third (G ∘ U true) := by
    have d (i) := mixed_third (hu i) (u0 i) hf dk sk inv (h i) hg gk
    have hn := kernel_speed_ne (hu true) (u0 true) hf dk sk inv (h true) nv
    rw [d,d,opp,map_neg]
    intro eq
    have eq' : (-σ (deriv (U true) 0) - σ (deriv (U true) 0)) • odd F G x k σ L v = 0 :=
      by rw [sub_smul,eq,sub_self]
    have hh := (smul_eq_zero.mp eq').resolve_right no
    exact hn (by linarith)
  apply sqrt_eventually_right
  have a (i) := hg.comp_of_eq (hu i) (u0 i)
  filter_upwards [he false,he true,third_ne_germ (a false) (a true) ne] with t ef et n
  rw [←ef,←et]
  exact n

#print axioms kernel_speed_ne
#print axioms mixed_position
#print axioms mixed_pair_ray
end
end MF25.RayJet
