import RayJet

/-! At a corank-one fold the same correction to the acceleration
works for both the output map and the observation. The corrected Jacobian
is the ordinary derivative plus a rank-one map on the kernel coordinate. -/
namespace MF25.RayJet
open Filter Topology Set
noncomputable section
set_option maxHeartbeats 800000

variable {X Y S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup S] [NormedSpace ℝ S]
    {x k : X} {σ : X →L[ℝ] ℝ} {F : X → Y} {G : X → S}
    {Z : ℝ → X} {v : Y} {L : Y →L[ℝ] X}

def offset (Z : ℝ → X) (k : X) (σ : X →L[ℝ] ℝ) : X :=
  acc Z + ((σ (deriv Z 0))^2 - σ (acc Z)) • k

theorem offset_component (Z : ℝ → X) (sk : σ k = 1) :
    σ (offset Z k σ) = (σ (deriv Z 0))^2 := by
  simp only [offset,map_add,map_smul,smul_eq_mul,sk]
  ring

theorem aug_kernel (dk : fderiv ℝ F x k = 0) (sk : σ k = 1) :
    aug F x k σ k = quad F x k := by
  rw [aug_apply,dk,sk,one_smul,zero_add]

theorem jet_apply_smul (M : X →L[ℝ] Y) (a : ℝ) (v : X) :
    (a • M) v = a • M v := rfl

theorem jet_apply_add (M N : X →L[ℝ] Y) (v : X) : (M+N) v = M v + N v := rfl

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace S]

theorem lift_acc (hz : AnalyticAt ℝ Z 0) (z0 : Z 0 = x)
    (hf : AnalyticAt ℝ F x) (dk : fderiv ℝ F x k = 0) (sk : σ k = 1)
    (hk : deriv Z 0 = σ (deriv Z 0) • k) :
    acc (F ∘ Z) = aug F x k σ (offset Z k σ) := by
  subst x
  rw [aug_apply,offset_component Z sk]
  have hh := chain_two hz hf
  rw [hk] at hh
  conv_lhs =>
    unfold acc
    rw [hh]
  unfold offset acc quad
  simp only [map_add,map_smul,jet_apply_smul,dk,smul_zero,add_zero]
  module

theorem jet_lift (hz : AnalyticAt ℝ Z 0) (z0 : Z 0 = x)
    (hf : AnalyticAt ℝ F x) (dk : fderiv ℝ F x k = 0) (sk : σ k = 1)
    (inv : Function.LeftInverse L (aug F x k σ))
    (h : F ∘ Z =ᶠ[𝓝 (0:ℝ)] fun t => F x + t^2 • v) :
    deriv Z 0 = σ (deriv Z 0) • k ∧ offset Z k σ = L v ∧ σ (L v) = (σ (deriv Z 0))^2 := by
  subst x
  obtain ⟨h₀,h₂⟩ := acc_eq_of_square h
  have ker : fderiv ℝ F (Z 0) (deriv Z 0) = 0 :=
    (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hz.differentiableAt.hasDerivAt).deriv.symm.trans h₀
  have hk : deriv Z 0 = σ (deriv Z 0) • k := by
    apply inv.injective
    rw [map_smul,aug_kernel dk sk,aug_apply,ker,zero_add]
  have hl : offset Z k σ = L v := by
    rw [← h₂,lift_acc hz rfl hf dk sk hk]
    exact (inv _).symm
  exact ⟨hk,hl,hl ▸ offset_component Z sk⟩

theorem mixed_acc (hz : AnalyticAt ℝ Z 0) (z0 : Z 0 = x)
    (hf : AnalyticAt ℝ F x) (dk : fderiv ℝ F x k = 0) (sk : σ k = 1)
    (inv : Function.LeftInverse L (aug F x k σ))
    (h : F ∘ Z =ᶠ[𝓝 (0:ℝ)] fun t => F x + t^2 • v)
    (hg : AnalyticAt ℝ G x) (gk : fderiv ℝ G x k = 0) :
    deriv (G ∘ Z) 0 = 0 ∧ acc (G ∘ Z) = aug G x k σ (L v) := by
  obtain ⟨hk,hl,_⟩ := jet_lift hz z0 hf dk sk inv h
  refine ⟨?_,(lift_acc hz z0 hg gk sk hk).trans (congrArg (aug G x k σ) hl)⟩
  subst x
  rw [(hg.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hz.differentiableAt.hasDerivAt).deriv,
      hk,map_smul,gk,smul_zero]

theorem mixed_speed (hz : AnalyticAt ℝ Z 0) (z0 : Z 0 = x)
    (hf : AnalyticAt ℝ F x) (dk : fderiv ℝ F x k = 0) (sk : σ k = 1)
    (inv : Function.LeftInverse L (aug F x k σ))
    (h : F ∘ Z =ᶠ[𝓝 (0:ℝ)] fun t => F x + t^2 • v)
    (hg : AnalyticAt ℝ G x) (gk : fderiv ℝ G x k = 0)
    {g : ℝ → S} (same : ∀ᶠ t in 𝓝[>] (0:ℝ), g (t^2) = G (Z t)) :
    Tendsto (fun t : ℝ => t⁻¹ • (g t - G x)) (𝓝[>] 0) (𝓝 (aug G x k σ (L v))) := by
  obtain ⟨d,e⟩ := mixed_acc hz z0 hf dk sk inv h hg gk
  rw [← e]
  apply straight_square (hg.comp_of_eq hz z0) d
  filter_upwards [same] with t ht
  simp only [Function.comp_apply,z0,ht]

#print axioms lift_acc
#print axioms jet_lift
#print axioms mixed_acc
#print axioms mixed_speed
end
end MF25.RayJet
