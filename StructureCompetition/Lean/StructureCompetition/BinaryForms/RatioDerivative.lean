module

public import StructureCompetition.BinaryForms.CompactGraph
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-! The transverse derivative times the ratio equals the critical polynomial, also at disk coordinate zero. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {H : ℂ[X]} {q t : ℂ}

theorem eval_product_smooth (H : ℂ[X]) :
    ContDiff ℂ 1 (fun p : ℂ × ℂ => H.eval (p.1*p.2)) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    fun_prop

theorem ratio_smooth (d : ℕ) (H : ℂ[X]) :
    ContDiff ℂ 1 (fun p : ℂ × ℂ => ratioEquation d H p.1 p.2) :=
  (eval_product_smooth H).sub (by fun_prop)

theorem ratio_partial (hd : 0<d) (he : ratioEquation d H q t=0)
    (hn : (diskCritical d H).eval (q*t)≠0) :
    ∃ c : ℂ, c≠0 ∧ HasDerivAt (ratioEquation d H q) c t := by
  have hh := ((H.hasDerivAt (q*t)).comp t ((hasDerivAt_id' t).const_mul q)).sub
    (((hasDerivAt_id' t).fun_pow d).const_mul (1+(q^d)^2))
  refine ⟨_,?_,hh⟩
  intro hc
  apply hn
  rw [ratioEquation,sub_eq_zero] at he
  rw [diskCritical_eval,he]
  conv_rhs => rw [←mul_zero t,←hc]
  conv_lhs =>
    rhs;rhs;rhs
    rw [show t^d=t^(d-1)*t by rw [←pow_succ,Nat.sub_add_cancel hd]]
  ring

theorem span_invertible {c : ℂ} (hc : c≠0) :
    (ContinuousLinearMap.toSpanSingleton ℂ c).IsInvertible := by
  let A := ContinuousLinearMap.toSpanSingleton ℂ c
  have hb : Function.Bijective A.toLinearMap := by
    refine ⟨fun x y h => mul_right_cancel₀ hc h,fun z => ⟨z/c,?_⟩⟩
    exact div_mul_cancel₀ _ hc
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap hb).toContinuousLinearEquiv,rfl⟩

end
end StructureCompetition.BinaryForms
