module

public import Batteries.Tactic.OpenPrivate
public import O5QuadraticEnergy
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

open MAIS.SelectionEnergy (firstWeight secondWeight outputWeight)

/-! The analytic hypothesis of the classical gradient inequality is
verified for the exact quadratic training objective. The inequality
itself is not an axiom or supplied hypothesis here. -/
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy Finset Set
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [Fintype I]

theorem analyticAt_quadraticObjective (rate : ℝ) (p : Params I G) :
    AnalyticAt ℝ (quadraticObjective rate) p := by
  have hu (i : I) (a : G) : AnalyticAt ℝ (fun q : Params I G => q.1 i a) p :=
    (firstWeight i a).analyticAt p
  have hv (i : I) (a : G) : AnalyticAt ℝ (fun q : Params I G => q.2.1 i a) p :=
    (secondWeight i a).analyticAt p
  have hw (i : I) (a : G) : AnalyticAt ℝ (fun q : Params I G => q.2.2 i a) p :=
    (outputWeight i a).analyticAt p
  have hLogit (a b c : G) :
      AnalyticAt ℝ (fun q : Params I G => quadraticLogits q a b c) p := by
    unfold quadraticLogits
    apply Finset.analyticAt_fun_sum
    intro i _
    fun_prop
  have hRow (a b : G) :
      AnalyticAt ℝ (fun q : Params I G => crossEntropy (quadraticLogits q a b) (a*b)) p := by
    unfold crossEntropy
    have hS := Finset.analyticAt_fun_sum (Finset.univ : Finset G) (fun c _ =>
      (hLogit a b c).rexp')
    have hPos : 0 < ∑ c, Real.exp (quadraticLogits p a b c) :=
      Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty
    have hL : AnalyticAt ℝ (fun q : Params I G =>
        Real.log (∑ c, Real.exp (quadraticLogits q a b c))) p :=
      AnalyticAt.comp (g := Real.log)
        (f := fun q : Params I G => ∑ c, Real.exp (quadraticLogits q a b c))
        (x := p) (analyticAt_log hPos) hS
    exact hL.fun_sub (hLogit a b (a*b))
  have hA (a : G) := Finset.analyticAt_fun_sum (Finset.univ : Finset G) (fun b _ => hRow a b)
  have hCE := Finset.analyticAt_fun_sum (Finset.univ : Finset G) (fun a _ => hA a)
  have hPenalty : AnalyticAt ℝ (fun q : Params I G => normSq q) p := by
    unfold normSq networkSqNorm parameterSqNorm sqNorm
    apply Finset.analyticAt_fun_sum
    intro i _
    exact ((Finset.analyticAt_fun_sum (Finset.univ : Finset G) (fun a _ => (hu i a).fun_pow 2)).fun_add
      (Finset.analyticAt_fun_sum (Finset.univ : Finset G) (fun a _ => (hv i a).fun_pow 2))).fun_add
      (Finset.analyticAt_fun_sum (Finset.univ : Finset G) (fun a _ => (hw i a).fun_pow 2))
  unfold quadraticObjective tableMean
  have hd : (Fintype.card G : ℝ)^2 ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact (hCE.fun_div analyticAt_const hd).fun_add
    ((analyticAt_const (v:=rate)).fun_mul hPenalty)

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.analyticAt_quadraticObjective
