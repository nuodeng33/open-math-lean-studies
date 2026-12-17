module

public import O5ReluFirstPhysicalMode
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! The single auxiliary exponential coordinate of the original
nonzero-prefix argument, using the genuine Euclidean L² direct sum. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology NNReal
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype F]

abbrev Aug (E : Type*) := WithLp 2 (E × ℝ)

def augEquiv : Aug E ≃L[ℝ] E × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ

def augEncode : E × ℝ →L[ℝ] Aug E := (augEquiv : Aug E ≃L[ℝ] E × ℝ).symm.toContinuousLinearMap

@[simp] theorem aug_fst (x : E) (h : ℝ) : (WithLp.ofLp (augEncode (x,h))).1 = x := rfl

@[simp] theorem aug_snd (x : E) (h : ℝ) : (WithLp.ofLp (augEncode (x,h))).2 = h := rfl

@[simp] theorem aug_unpack (x : Aug E) : augEncode (WithLp.ofLp x) = x := rfl

theorem aug_nonzero_of_scalar {x : E} {h : ℝ} (hh : h ≠ 0) : augEncode (x,h) ≠ 0 := by
  intro he
  apply hh
  calc
    _ = (WithLp.ofLp (augEncode (x,h))).2 := (aug_snd x h).symm
    _ = _ := by rw [he]; rfl

theorem aug_norm_error (x : E) : ‖augEncode (x,0)‖ = ‖x‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  change √(‖x‖^2+‖(0:ℝ)‖^2) = ‖x‖
  simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,Real.sqrt_sq (norm_nonneg _)]

theorem aug_norm_majorizes (x : E) (h : ℝ) : ‖x‖+|h| ≤ 2*‖augEncode (x,h)‖ := by
  have hs := WithLp.prod_norm_sq_eq_of_L2 (augEncode (x,h))
  change ‖augEncode (x,h)‖^2 = ‖(WithLp.ofLp (augEncode (x,h))).1‖^2+
    ‖(WithLp.ofLp (augEncode (x,h))).2‖^2 at hs
  rw [aug_fst,aug_snd,Real.norm_eq_abs] at hs
  have hx : ‖x‖ ≤ ‖augEncode (x,h)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith only [hs,sq_nonneg |h|])
  have hh : |h| ≤ ‖augEncode (x,h)‖ :=
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by nlinarith only [hs,sq_nonneg ‖x‖])
  linarith only [hx,hh]

def augOperator (A : E →L[ℝ] E) (mu : ℝ) : Aug E →L[ℝ] Aug E :=
  augEncode.comp (((A.comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
    (mu • ContinuousLinearMap.snd ℝ E ℝ)).comp augEquiv.toContinuousLinearMap)

@[simp] theorem augOperator_apply (A : E →L[ℝ] E) (mu : ℝ) (x : E) (h : ℝ) :
    augOperator A mu (augEncode (x,h)) = augEncode (A x,mu*h) := rfl

theorem augOperator_symmetric (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric) (mu : ℝ) :
    (augOperator A mu).toLinearMap.IsSymmetric := by
  intro x y
  let p := WithLp.ofLp x
  let q := WithLp.ofLp y
  change inner ℝ (augOperator A mu (augEncode p)) (augEncode q) =
    inner ℝ (augEncode p) (augOperator A mu (augEncode q))
  rcases p with ⟨u,h⟩
  rcases q with ⟨v,k⟩
  rw [augOperator_apply,augOperator_apply,WithLp.prod_inner_apply,WithLp.prod_inner_apply,
    aug_fst,aug_snd,aug_fst,aug_snd,aug_fst,aug_snd,aug_fst,aug_snd]
  rw [show inner ℝ (A u) v = inner ℝ u (A v) from hA u v]
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

theorem augOperator_ray (A : E →L[ℝ] E) (mu : ℝ) (x : E) (h : ℝ) :
    ray (augOperator A mu) (augEncode (x,h)) = ray A x + mu*h^2 := by
  rw [ray,augOperator_apply,WithLp.prod_inner_apply,aug_fst,aug_snd,aug_fst,aug_snd,ray]
  simp only [RCLike.inner_apply,RCLike.conj_to_real]
  ring

theorem ray_positive_scale (A : E →L[ℝ] E) (a : ℝ) (u : E) :
    ray A (a • u) = a^2 * ray A u := by
  rw [ray,map_smul,real_inner_smul_left,real_inner_smul_right,ray]
  ring

theorem scalar_exp_deriv (mu t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (mu*t)) (mu*Real.exp (mu*t)) t := by
  simpa only [id_eq,mul_one,mul_comm] using ((hasDerivAt_id t).const_mul mu).exp

theorem scalar_exp_lipschitz {mu : ℝ} (hmu : mu < 0) (a c : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun t : ℝ => Real.exp (mu*t)) (Icc a c) := by
  let K : ℝ≥0 := ⟨(-mu)*Real.exp (mu*a),mul_nonneg (neg_nonneg.mpr hmu.le) (Real.exp_pos _).le⟩
  refine ⟨K,(convex_Icc a c).lipschitzOnWith_of_nnnorm_deriv_le
    (fun t _ => (scalar_exp_deriv mu t).differentiableAt) ?_⟩
  intro t ht
  rw [(scalar_exp_deriv mu t).deriv]
  change ‖mu*Real.exp (mu*t)‖ ≤ (-mu)*Real.exp (mu*a)
  rw [Real.norm_eq_abs,abs_mul,abs_of_neg hmu,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht.1 hmu.le)) (neg_nonneg.mpr hmu.le)

theorem aug_velocity (A : E →L[ℝ] E) (mu : ℝ) {y : ℝ → E} {e : E} {t : ℝ}
    (hd : HasDerivAt y (A (y t)+e) t) :
    let u := fun t => augEncode (y t, Real.exp (mu*t))
    HasDerivAt u (augOperator A mu (u t)+augEncode (e,0)) t := by
  dsimp only
  have h := augEncode.hasFDerivAt.comp_hasDerivAt t (hd.prodMk (scalar_exp_deriv mu t))
  convert h using 1
  all_goals first
    | exact funext (fun _ => rfl)
    | rw [augOperator_apply, ← map_add]
      exact congrArg augEncode (by simp)

theorem aug_profile_projects {u : ℝ → Aug E} {w : Aug E} {d : ℝ}
    (h : Tendsto (fun t => Real.exp (-d*t) • u t) atTop (𝓝 w)) :
    Tendsto (fun t => Real.exp (-d*t) • WithLp.ofLp (u t)) atTop (𝓝 (WithLp.ofLp w)) := by
  have he := ((augEquiv : Aug E ≃L[ℝ] E × ℝ).continuous.tendsto w).comp h
  exact he.congr (fun t => (augEquiv : Aug E ≃L[ℝ] E × ℝ).map_smul _ _)

#print axioms augOperator_symmetric
#print axioms aug_velocity
end
end MAIS.O5ExponentialAngular
