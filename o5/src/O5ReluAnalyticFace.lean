module

public import Batteries.Tactic.OpenPrivate
public import O5QuadraticEnergy
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import MAISSelectionFace
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

open MAIS.SelectionEnergy (firstWeight secondWeight outputWeight)

/-! In the ReLU model the physical objective has an analytic
extension on each actual gate face, by restricting the original
unfrozen objective to that face and using its own fixed mask. -/
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionEnergy Filter Set Finset
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [Fintype I]

theorem analyticAt_frozenPhysicalObjective (rate : ℝ) (b : GateMask I G) (p : Params I G) :
    AnalyticAt ℝ (frozenObjective rate b) p := by
  have hu (i : I) (a : G) : AnalyticAt ℝ (fun q : Params I G => q.1 i a) p :=
    (firstWeight i a).analyticAt p
  have hv (i : I) (a : G) : AnalyticAt ℝ (fun q : Params I G => q.2.1 i a) p :=
    (secondWeight i a).analyticAt p
  have hw (i : I) (a : G) : AnalyticAt ℝ (fun q : Params I G => q.2.2 i a) p :=
    (outputWeight i a).analyticAt p
  have hLogit (a c d : G) :
      AnalyticAt ℝ (fun q : Params I G => frozenLogits b q a c d) p := by
    unfold frozenLogits
    apply Finset.analyticAt_fun_sum
    intro i _
    cases h : b i a c with
    | false => simpa [h] using (analyticAt_const (v := (0:ℝ)) (x := p))
    | true => simpa only [h,if_true] using ((hu i a).fun_add (hv i c)).fun_mul (hw i d)
  have hRow (a c : G) :
      AnalyticAt ℝ (fun q : Params I G => crossEntropy (frozenLogits b q a c) (a*c)) p := by
    unfold crossEntropy
    have hS := Finset.analyticAt_fun_sum (Finset.univ : Finset G)
      (fun d _ => (hLogit a c d).rexp')
    have hPos : 0 < ∑ d, Real.exp (frozenLogits b p a c d) :=
      Finset.sum_pos (fun d _ => Real.exp_pos _) Finset.univ_nonempty
    have hL : AnalyticAt ℝ (fun q : Params I G =>
        Real.log (∑ d, Real.exp (frozenLogits b q a c d))) p :=
      AnalyticAt.comp (g := Real.log)
        (f := fun q : Params I G => ∑ d, Real.exp (frozenLogits b q a c d))
        (x := p) (analyticAt_log hPos) hS
    exact hL.fun_sub (hLogit a c (a*c))
  have hA (a : G) := Finset.analyticAt_fun_sum (Finset.univ : Finset G) (fun c _ => hRow a c)
  have hCE := Finset.analyticAt_fun_sum (Finset.univ : Finset G) (fun a _ => hA a)
  have hPenalty : AnalyticAt ℝ (fun q : Params I G => normSq q) p := by
    unfold normSq networkSqNorm parameterSqNorm sqNorm
    apply Finset.analyticAt_fun_sum
    intro i _
    exact ((Finset.analyticAt_fun_sum (Finset.univ : Finset G) (fun a _ => (hu i a).fun_pow 2)).fun_add
      (Finset.analyticAt_fun_sum (Finset.univ : Finset G) (fun a _ => (hv i a).fun_pow 2))).fun_add
      (Finset.analyticAt_fun_sum (Finset.univ : Finset G) (fun a _ => (hw i a).fun_pow 2))
  unfold frozenObjective tableMean
  have hd : (Fintype.card G : ℝ)^2 ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact (hCE.fun_div analyticAt_const hd).fun_add
    ((analyticAt_const (v:=rate)).fun_mul hPenalty)

theorem analytic_face_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : E →L[ℝ] Params I G) (rate : ℝ) (b : GateMask I G) :
    AnalyticOnNhd ℝ (fun x => frozenObjective rate b (j x)) univ ∧
    EqOn (fun x => objective rate (j x)) (fun x => frozenObjective rate b (j x))
      {x | ClosedAt b (j x)} := by
  constructor
  · intro x _
    exact (analyticAt_frozenPhysicalObjective rate b (j x)).comp (j.analyticAt x)
  · intro x hx
    have hm := frozen_eq_raw b (j x) hx
    change objective rate (j x) = frozenObjective rate b (j x)
    simp [objective,frozenObjective,decayObjective,networkCrossEntropy,normSq,hm,rawLogits]

/-- In Euclidean face coordinates, a physical Clarke velocity tangent
to this face is exactly minus the gradient of the analytic extension. -/
theorem gradient_on_actual_gate_face {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (j : E →L[ℝ] Params I G)
    (hm : ∀ x y, euclideanCovector (j x) (j y) = inner ℝ x y)
    (rate : ℝ) (b : GateMask I G) (x v : E)
    (hb : ClosedAt b (j x)) (ht : ∀ d, Tangent (j x) (j d))
    (hc : -euclideanCovector (j v) ∈ clarke rate (j x)) :
    gradient (fun z => frozenObjective rate b (j z)) x = -v := by
  have hF := (analyticAt_frozenPhysicalObjective rate b (j x)).differentiableAt.hasFDerivAt
  have hD := hF.comp x j.hasFDerivAt
  have hE : (fderiv ℝ (frozenObjective rate b) (j x)).comp j =
      InnerProductSpace.toDual ℝ E (-v) := by
    ext d
    have hh := clarke_apply_tangent rate b (j x) (j d) hb (ht d) hc
    change (fderiv ℝ (frozenObjective rate b) (j x)) (j d) = inner ℝ (-v) d
    simpa only [ContinuousLinearMap.neg_apply,hm,inner_neg_left] using hh.symm
  rw [hE] at hD
  exact (hasGradientAt_iff_hasFDerivAt.mpr hD).gradient

/-- The same actual Euclidean gradient identity holds in the smooth
squared network without a tangent-face restriction. -/
theorem gradient_of_quadratic_physical_velocity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (j : E →L[ℝ] Params I G)
    (hm : ∀ x y, euclideanCovector (j x) (j y) = inner ℝ x y)
    (rate : ℝ) (x v : E) (hc : -euclideanCovector (j v) ∈ quadraticClarke rate (j x)) :
    gradient (fun z => quadraticObjective rate (j z)) x = -v := by
  have hF := (differentiable_quadraticObjective rate (j x)).hasFDerivAt
  have hD := hF.comp x j.hasFDerivAt
  have hE : (fderiv ℝ (quadraticObjective rate) (j x)).comp j =
      InnerProductSpace.toDual ℝ E (-v) := by
    ext d
    have hh := qDirection_of_clarke hc (j d)
    have hQ := qDirection_of_fderiv hF (j d)
    rw [← hQ] at hh
    change (fderiv ℝ (quadraticObjective rate) (j x)) (j d) = inner ℝ (-v) d
    simpa only [ContinuousLinearMap.neg_apply,hm,inner_neg_left] using hh.symm
  rw [hE] at hD
  exact (hasGradientAt_iff_hasFDerivAt.mpr hD).gradient

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.analytic_face_extension
#print axioms MAIS.O5Regular.gradient_on_actual_gate_face
#print axioms MAIS.O5Regular.gradient_of_quadratic_physical_velocity
