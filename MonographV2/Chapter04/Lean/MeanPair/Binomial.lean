module

public import MeanPair.Series
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution

/-! MEAN-PAIR. Existence and uniqueness of the monic formal square root over the reals. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

def IsRoot (M : ℝ[X]) (u : PS) : Prop :=
  PowerSeries.constantCoeff u = 1 ∧ u^2 = reverseAt 16 M

open PowerSeries in
lemma binomial_square : (binomialSeries ℝ (1/2 : ℝ))^2 = 1 + PowerSeries.X := by
  rw [sq,← binomialSeries_add,show (1/2 : ℝ)+1/2 = ((1 : ℕ) : ℝ) by norm_num,
    binomialSeries_nat,pow_one]

open PowerSeries in
lemma exists_root (h : Top 16 M) : ∃ u : PS, IsRoot M u := by
  let p := reverseAt 16 M - 1
  have hz : PowerSeries.constantCoeff p = 0 := by
    rw [show p = reverseAt 16 M - 1 from rfl,map_sub,map_one,reverse_top h,sub_self]
  have ha := HasSubst.of_constantCoeff_zero' hz
  let g : PS →ₐ[ℝ] PS := substAlgHom ha
  let t := binomialSeries ℝ (1/2 : ℝ)
  have hx : g PowerSeries.X = p := by
    unfold g
    rw [coe_substAlgHom]
    exact subst_X (R := ℝ) ha
  have he : (g t)^2 = reverseAt 16 M := by
    rw [← map_pow,show t^2 = 1+PowerSeries.X from binomial_square,map_add,map_one,hx]
    unfold p
    ring
  have hs := congrArg PowerSeries.constantCoeff he
  rw [map_pow,reverse_top h] at hs
  rcases sq_eq_one_iff.mp hs with e|e
  · exact ⟨g t,e,he⟩
  exact ⟨-(g t),by rw [map_neg,e,neg_neg],by rw [neg_sq,he]⟩

lemma IsRoot.unique {u v : PS} (a : IsRoot M u) (b : IsRoot M v) : u = v := by
  have he : (u+v)*(u-v)=0 := by rw [←sq_sub_sq,a.2,b.2,sub_self]
  rcases mul_eq_zero.mp he with h|h
  · have hs := congrArg PowerSeries.constantCoeff h
    rw [map_add,a.1,b.1,map_zero] at hs
    norm_num at hs
  exact sub_eq_zero.mp h

end
end MultiplicationBudget.MeanPair
