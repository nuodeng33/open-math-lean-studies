import MixedVelocity

/-! An odd coefficient test for separation within a single fold.
The third-order displacement of the lift cancels between the output
and the observation. The remaining obstruction is linear in the ray. -/
namespace MF25.RayJet
open Filter Topology Set
noncomputable section
set_option maxHeartbeats 1100000

variable {X Y S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup S] [NormedSpace ℝ S]
    {x k : X} {σ : X →L[ℝ] ℝ} {F : X → Y} {G : X → S}
    {Z : ℝ → X} {v : Y} {L : Y →L[ℝ] X}

def cubic (F : X → Y) (x k : X) (σ : X →L[ℝ] ℝ) : X →L[ℝ] Y :=
  σ.smulRight (fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x k k k) +
    (6:ℝ) • fderiv ℝ (fderiv ℝ F) x k

theorem cubic_apply (F : X → Y) (x k : X) (σ : X →L[ℝ] ℝ) (v : X) :
    cubic F x k σ v =
      σ v • fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x k k k +
      (6:ℝ) • fderiv ℝ (fderiv ℝ F) x k v := rfl

def odd (F : X → Y) (G : X → S) (x k : X) (σ : X →L[ℝ] ℝ) (L : Y →L[ℝ] X) :
    Y →L[ℝ] S :=
  (cubic G x k σ - aug G x k σ ∘L L ∘L cubic F x k σ) ∘L L

theorem odd_apply (F : X → Y) (G : X → S) (x k : X) (σ : X →L[ℝ] ℝ)
    (L : Y →L[ℝ] X) (v : Y) :
    odd F G x k σ L v = cubic G x k σ (L v) -
      aug G x k σ (L (cubic F x k σ (L v))) := rfl

def third (Z : ℝ → X) := deriv (deriv (deriv Z)) 0

def shift (Z : ℝ → X) (k : X) (σ : X →L[ℝ] ℝ) :=
  third Z + (12 * σ (deriv Z 0) * (σ (acc Z) - σ (deriv Z 0)^2) - σ (third Z)) • k

theorem shift_component (Z : ℝ → X) (sk : σ k = 1) :
    σ (shift Z k σ) = 12 * σ (deriv Z 0) * (σ (acc Z) - σ (deriv Z 0)^2) := by
  simp only [shift,map_add,map_smul,smul_eq_mul,sk]
  ring

theorem third_of_square {x v : X} (h : Z =ᶠ[𝓝 (0:ℝ)] fun t => x + t^2 • v) :
    third Z = 0 := by
  have d (s : ℝ) : HasDerivAt (fun t : ℝ => x + t^2 • v) ((2*s) • v) s := by
    simpa using (((hasDerivAt_id' s).pow 2).smul_const v).const_add x
  have e : deriv Z =ᶠ[𝓝 (0:ℝ)] fun s => (2*s) • v :=
    h.eventuallyEq_nhds.mono fun s he => he.deriv_eq.trans (d s).deriv
  have d' (s : ℝ) : HasDerivAt (fun t : ℝ => (2*t) • v) ((2:ℝ) • v) s := by
    simpa using ((hasDerivAt_id' s).const_mul 2).smul_const v
  have e' : deriv (deriv Z) =ᶠ[𝓝 (0:ℝ)] fun _ => (2:ℝ) • v :=
    e.eventuallyEq_nhds.mono fun s he => he.deriv_eq.trans (d' s).deriv
  exact e'.deriv_eq.trans (hasDerivAt_const _ _).deriv

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace S]

theorem lift_third (hz : AnalyticAt ℝ Z 0) (z0 : Z 0 = x)
    (hf : AnalyticAt ℝ F x) (dk : fderiv ℝ F x k = 0) (sk : σ k = 1)
    (hk : deriv Z 0 = σ (deriv Z 0) • k) :
    third (F ∘ Z) =
      aug F x k σ (shift Z k σ) + σ (deriv Z 0) • cubic F x k σ (offset Z k σ) := by
  subst x
  have hh := chain_three hz hf
  dsimp only at hh
  rw [hk] at hh
  rw [aug_apply,shift_component Z sk,cubic_apply,offset_component Z sk]
  unfold shift offset acc quad third
  rw [hh]
  simp only [map_add,map_smul,jet_apply_smul,dk,smul_zero,add_zero]
  module

theorem mixed_third (hz : AnalyticAt ℝ Z 0) (z0 : Z 0 = x)
    (hf : AnalyticAt ℝ F x) (dk : fderiv ℝ F x k = 0) (sk : σ k = 1)
    (inv : Function.LeftInverse L (aug F x k σ))
    (h : F ∘ Z =ᶠ[𝓝 (0:ℝ)] fun t => F x + t^2 • v)
    (hg : AnalyticAt ℝ G x) (gk : fderiv ℝ G x k = 0) :
    third (G ∘ Z) = σ (deriv Z 0) • odd F G x k σ L v := by
  obtain ⟨hk,hl,_⟩ := jet_lift hz z0 hf dk sk inv h
  have e := lift_third hz z0 hf dk sk hk
  rw [hl,third_of_square h] at e
  have w := congrArg L (eq_neg_of_add_eq_zero_left e.symm)
  rw [inv _,map_neg,map_smul] at w
  rw [lift_third hz z0 hg gk sk hk,hl,w,map_neg,map_smul,odd_apply,smul_sub,sub_eq_add_neg,
    add_comm]

#print axioms third_of_square
#print axioms lift_third
#print axioms mixed_third
end
end MF25.RayJet
