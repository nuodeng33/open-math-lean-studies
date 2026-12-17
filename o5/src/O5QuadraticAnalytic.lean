module

public import Batteries.Tactic.OpenPrivate
public import O5QuadraticReach
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

open MAIS.SelectionEnergy (firstWeight secondWeight outputWeight)

/-! Exact removable quadratic-flow singularity at the paper's inverse
time s = exp(-2 λ t). The analytic extension is a theorem about the
actual data gradient. Analytic ODE existence/uniqueness is separate. -/
open MAIS.Decay MAIS.SelectionRadial
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

omit [Group G] [Fintype G] [DecidableEq G] [DecidableEq I] in
theorem scaled_quadraticLogits (s : ℝ) (p : Params I G) (a b c : G) :
    quadraticLogits (s • p) a b c = s^3*quadraticLogits p a b c := by
  simp only [quadraticLogits,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_eq_mul]
  ring

omit [Group G] [Fintype G] [DecidableEq G] [DecidableEq I] in
theorem scaled_quadraticDLogits (s : ℝ) (p d : Params I G) (a b c : G) :
    quadraticDLogits (s • p) d a b c = s^2*quadraticDLogits p d a b c := by
  simp only [quadraticDLogits,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_eq_mul]
  ring

def quadraticScaledPartial (x : ℝ × Params I G) (d : Params I G) : ℝ :=
  tableMean (fun a b =>
    (∑ c, softmaxQ (fun j => x.1^3 * quadraticLogits x.2 a b j) c *
      quadraticDLogits x.2 d a b c) - quadraticDLogits x.2 d a b (a*b))

def quadraticRegularField (x : ℝ × Params I G) : Params I G :=
  (fun i a => quadraticScaledPartial x (coordU i a),
    fun i a => quadraticScaledPartial x (coordV i a),
    fun i a => quadraticScaledPartial x (coordW i a))

omit [DecidableEq G] [DecidableEq I] in
theorem quadraticScaledPartial_factor (s : ℝ) (p d : Params I G) :
    quadraticDataPartial (s • p) d = s^2 * quadraticScaledPartial (s,p) d := by
  have h (a b : G) : quadraticLogits (s • p) a b = fun c => s^3*quadraticLogits p a b c :=
    funext (scaled_quadraticLogits s p a b)
  unfold quadraticDataPartial quadraticScaledPartial tableMean
  simp only [h,scaled_quadraticDLogits]
  rw [← mul_div_assoc]
  simp only [Finset.mul_sum,mul_sub]
  apply congrArg (fun x : ℝ => x / (Fintype.card G:ℝ)^2)
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  ring

theorem quadraticR_factor (s : ℝ) (p : Params I G) :
    quadraticR (s • p) = s^2 • quadraticRegularField (s,p) := by
  apply Prod.ext
  · funext i a
    exact quadraticScaledPartial_factor s p _
  · apply Prod.ext <;> funext i a <;> exact quadraticScaledPartial_factor s p _

theorem quadraticR_div_factor {s : ℝ} (hs : s ≠ 0) (p : Params I G) :
    (s^2)⁻¹ • quadraticR (s • p) = quadraticRegularField (s,p) := by
  rw [quadraticR_factor,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hs),one_smul]

omit [DecidableEq G] [DecidableEq I] in
private theorem analyticAt_quadraticScaledPartial (d : Params I G) (x : ℝ × Params I G) :
    AnalyticAt ℝ (fun y => quadraticScaledPartial y d) x := by
  have hs : AnalyticAt ℝ (fun y : ℝ × Params I G => y.1) x := (ContinuousLinearMap.fst ℝ _ _).analyticAt x
  have hu (i : I) (a : G) : AnalyticAt ℝ (fun y : ℝ × Params I G => y.2.1 i a) x :=
    (firstWeight i a |>.comp (ContinuousLinearMap.snd ℝ _ _)).analyticAt x
  have hv (i : I) (a : G) : AnalyticAt ℝ (fun y : ℝ × Params I G => y.2.2.1 i a) x :=
    (secondWeight i a |>.comp (ContinuousLinearMap.snd ℝ _ _)).analyticAt x
  have hw (i : I) (a : G) : AnalyticAt ℝ (fun y : ℝ × Params I G => y.2.2.2 i a) x :=
    (outputWeight i a |>.comp (ContinuousLinearMap.snd ℝ _ _)).analyticAt x
  have hQ (a b c : G) : AnalyticAt ℝ (fun y : ℝ × Params I G => quadraticLogits y.2 a b c) x := by
    unfold quadraticLogits
    apply Finset.analyticAt_fun_sum
    intro i _
    fun_prop
  have hD (a b c : G) : AnalyticAt ℝ (fun y : ℝ × Params I G => quadraticDLogits y.2 d a b c) x := by
    unfold quadraticDLogits
    apply Finset.analyticAt_fun_sum
    intro i _
    fun_prop
  have hExp (a b c : G) :
      AnalyticAt ℝ (fun y : ℝ × Params I G => Real.exp (y.1^3 * quadraticLogits y.2 a b c)) x := by
    fun_prop
  have hSoft (a b c : G) :
      AnalyticAt ℝ (fun y : ℝ × Params I G => softmaxQ (fun j => y.1^3 * quadraticLogits y.2 a b j) c) x := by
    unfold softmaxQ
    exact (hExp a b c).fun_div (Finset.analyticAt_fun_sum _ fun j _ => hExp a b j)
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have hrow (a b : G) : AnalyticAt ℝ (fun y : ℝ × Params I G =>
      (∑ c, softmaxQ (fun j => y.1^3 * quadraticLogits y.2 a b j) c *
        quadraticDLogits y.2 d a b c) - quadraticDLogits y.2 d a b (a*b)) x := by
    refine (Finset.analyticAt_fun_sum _ fun c _ =>
      (hSoft a b c).fun_mul (hD a b c)).fun_sub (hD a b (a*b))
  unfold quadraticScaledPartial tableMean
  refine (Finset.analyticAt_fun_sum _ fun a _ =>
    Finset.analyticAt_fun_sum _ fun b _ => hrow a b).fun_div analyticAt_const ?_
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem analyticAt_quadraticRegularField (x : ℝ × Params I G) :
    AnalyticAt ℝ quadraticRegularField x := by
  unfold quadraticRegularField
  exact (AnalyticAt.pi fun i => AnalyticAt.pi fun a => analyticAt_quadraticScaledPartial _ x).prod
    ((AnalyticAt.pi fun i => AnalyticAt.pi fun a => analyticAt_quadraticScaledPartial _ x).prod
      (AnalyticAt.pi fun i => AnalyticAt.pi fun a => analyticAt_quadraticScaledPartial _ x))

/-- The numerator convention at zero is not used. This field is real analytic
through (0,p) and exactly equal to R(s p)/(2 λ s²) at every s ≠ 0. -/
theorem quadratic_desingularized_field {rate : ℝ} (_hr : 0 < rate) :
    ∃ F : (ℝ × Params I G) → Params I G,
      (∀ x, AnalyticAt ℝ F x) ∧
      ∀ (s : ℝ) (p : Params I G), s ≠ 0 →
        F (s,p) = (2*rate*s^2)⁻¹ • quadraticR (s • p) := by
  refine ⟨fun x => (2*rate)⁻¹ • quadraticRegularField x,
    ?_,fun s p hs => ?_⟩
  · intro x
    exact (analyticAt_const (v := (2*rate)⁻¹)).fun_smul (analyticAt_quadraticRegularField x)
  · change (2*rate)⁻¹ • quadraticRegularField (s,p) = _
    rw [← quadraticR_div_factor hs p,smul_smul]
    congr 1
    simp only [mul_inv_rev]
    ring

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.quadraticR_div_factor

#print axioms MAIS.O5Regular.quadratic_desingularized_field
