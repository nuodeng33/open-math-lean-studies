module
public import Ch6Upper.Plane56Readout
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

@[expose] public section

/-! Local motion of the signed scale in all 55 target coordinates.
The reference size is frozen at the original target. -/
namespace Ch6Upper.Plane56
open Set Filter Topology Polynomial JetWords.LowPlane Ch6Upper.BoxInverse
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

abbrev TargetSpace := VecN 55
abbrev Domain := TargetSpace × ℝ

private def mulEquiv (d : ℝ) (hd : d ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun u := u * d
  invFun u := u / d
  map_add' := fun a b => add_mul a b d
  map_smul' := fun a b => by simp [mul_assoc]
  left_inv u := mul_div_cancel_right₀ u hd
  right_inv u := div_mul_cancel₀ u hd
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.div_const d

theorem move_simple_zero {f : Domain → ℝ} {x : TargetSpace} {v d : ℝ}
    (hf : AnalyticAt ℝ f (x,v)) (root : f (x,v) = 0)
    (deriv : HasDerivAt (fun s => f (x,s)) d v) (hd : d ≠ 0) :
    ∃ g : TargetSpace → ℝ, g x = v ∧ DifferentiableAt ℝ g x ∧
      ∀ᶠ y in 𝓝 x, f (y,g y) = 0 := by
  have h := hf.hasStrictFDerivAt
  have part : ((fderiv ℝ f (x,v)).comp
      (ContinuousLinearMap.inr ℝ TargetSpace ℝ)).IsInvertible := by
    have eq := (h.hasFDerivAt.comp v (hasFDerivAt_prodMk_right x v)).unique deriv.hasFDerivAt
    refine ⟨mulEquiv d hd,?_⟩
    rw [eq]
    apply ContinuousLinearMap.ext
    intro u
    rfl
  exact ⟨h.implicitFunctionOfProdDomain part,
    (h.eventually_apply_eq_iff_implicitFunctionOfProdDomain part).self_of_nhds.mp rfl,
    (h.hasStrictFDerivAt_implicitFunctionOfProdDomain part).hasFDerivAt.differentiableAt,
    (h.eventually_apply_implicitFunctionOfProdDomain part).mono (fun _ h' => h'.trans root)⟩

def high (x : TargetSpace) : Block :=
  fun i => x ⟨54 - i.val,by omega⟩

def rescale (R δ : ℝ) (p : Domain) : Block := scaled (high p.1) R δ p.2

def equation (t u : Block → ℝ) (R δ : ℝ) (p : Domain) : ℝ :=
  JetWords.LowPlane.residual (p.1 5/R^51) (p.1 4/R^52) (p.1 3/R^53) δ
    (t ∘ scaled (high p.1) R δ) (u ∘ scaled (high p.1) R δ) p.2

theorem coordinate (p : Domain) (i : Fin 55) :
    AnalyticAt ℝ (fun w : Domain => w.1 i) p :=
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:= fun _ : Fin 55 => ℝ) i).analyticAt p.1).comp
    analyticAt_fst

theorem rescale_analytic {p : Domain} {R δ : ℝ} (hn : R * δ * p.2 ≠ 0) :
    AnalyticAt ℝ (rescale R δ) p := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  have h : AnalyticAt ℝ (fun q : Domain => R * δ * q.2) p :=
    analyticAt_const.mul analyticAt_snd
  exact (coordinate p ⟨54-i.val,by omega⟩).div (h.pow (weight i)) (pow_ne_zero _ hn)

theorem equation_analytic {p : Domain} {R δ : ℝ} {t u : Block → ℝ}
    (hn : R * δ * p.2 ≠ 0)
    (ht : AnalyticAt ℝ t (rescale R δ p)) (hu : AnalyticAt ℝ u (rescale R δ p)) :
    AnalyticAt ℝ (equation t u R δ) p := by
  have ha := rescale_analytic hn
  have dv : AnalyticAt ℝ (fun q : Domain => q.2) p := analyticAt_snd
  have r : R ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have c (i : Fin 55) (n : ℕ) : AnalyticAt ℝ (fun q : Domain => q.1 i/R^n) p :=
    (coordinate p i).div analyticAt_const (pow_ne_zero _ r)
  exact (((dv.pow 53).add (((ht.comp ha).mul (c 4 52)).mul dv)).add
    (((analyticAt_const.mul (c 5 51)).mul (hu.comp ha)).mul (dv.pow 2))).sub
      (analyticAt_const.mul (c 3 53))

#print axioms move_simple_zero
#print axioms rescale_analytic
#print axioms equation_analytic
end
end Ch6Upper.Plane56
