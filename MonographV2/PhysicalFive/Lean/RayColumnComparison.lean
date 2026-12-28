import MixedVelocity

/-! The rank-one correction and replacement of the marked column give
the same velocity and normal. The shear sends the chosen basis vector
to the normalized kernel vector. -/
namespace MF25.RayJet
open StructureCompetition.Transition45 Filter Topology Set
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5600

variable {X Y S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup S] [NormedSpace ℝ S]
    {x k e : X} {σ : X →L[ℝ] ℝ} {F : X → Y} {G : X → S}
    {J : Y →L[ℝ] X}

def shear (k e : X) (σ : X →L[ℝ] ℝ) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X + σ.smulRight (k-e)

theorem shear_apply (k e : X) (σ : X →L[ℝ] ℝ) (u : X) :
    shear k e σ u = u + σ u • (k-e) := rfl

theorem shear_normal (sk : σ k = 1) (se : σ e = 1) (u : X) :
    σ (shear k e σ u) = σ u := by
  rw [shear_apply,map_add,map_smul,map_sub,sk,se,sub_self,smul_zero,add_zero]

theorem shear_reverse (sk : σ k = 1) (se : σ e = 1) (u : X) :
    shear e k σ (shear k e σ u) = u := by
  rw [shear_apply,shear_normal sk se,shear_apply,smul_sub,smul_sub]
  abel

def column (F : X → Y) (x k e : X) (σ : X →L[ℝ] ℝ) : X →L[ℝ] Y :=
  fderiv ℝ F x + σ.smulRight (quad F x k - fderiv ℝ F x e)

theorem column_at (F : X → Y) (x : X) (sk : σ k = 1) (se : σ e = 1) :
    column F x k e σ e = aug F x k σ k - fderiv ℝ F x k := by
  change fderiv ℝ F x e + σ e • (quad F x k - fderiv ℝ F x e) = _
  rw [aug_apply,se,sk,one_smul,one_smul]
  abel

theorem column_shear (dk : fderiv ℝ F x k = 0) (sk : σ k = 1) (se : σ e = 1) (u : X) :
    column F x k e σ u = aug F x k σ (shear k e σ u) := by
  change fderiv ℝ F x u + σ u • (quad F x k - fderiv ℝ F x e) = _
  rw [aug_apply,shear_normal sk se,shear_apply,map_add,map_smul,map_sub,dk,smul_sub,
    zero_sub,smul_neg]
  abel

theorem column_comparison (dk : fderiv ℝ F x k = 0) (gk : fderiv ℝ G x k = 0)
    (sk : σ k = 1) (se : σ e = 1) (hJ : Function.LeftInverse J (aug F x k σ)) :
    let U := shear e k σ ∘L J
    Function.LeftInverse U (column F x k e σ) ∧
    (∀ v, σ (U v) = σ (J v)) ∧
    ∀ v, column G x k e σ (U v) = aug G x k σ (J v) := by
  refine ⟨fun u => ?_,fun v => shear_normal se sk (J v),fun v => ?_⟩
  · change shear e k σ (J (column F x k e σ u)) = u
    rw [column_shear dk sk se,hJ _,shear_reverse sk se]
  change column G x k e σ (shear e k σ (J v)) = _
  rw [column_shear gk sk se,shear_reverse se sk]

#print axioms column_comparison
end
end MF25.RayJet
