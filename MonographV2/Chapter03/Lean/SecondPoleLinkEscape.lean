import SecondPoleLinkConstantCompare
import SecondPoleLinkSteepEnd
import SecondPoleLinkRegions

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource


def secondBoundedConstant (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  let u := secondOriginalOddRow
  let a := actualSecondShiftedA
  let b := secondFiniteShiftedB
  ∃ A B, SecondConstantScale q A B ∧ v z.x≤1 ∧ v z.u≤1 ∧
    v (z.u-2*z.t)≤max (v z.x) (v z.c⁻¹) ∧
    (v z.x≤v z.c⁻¹ ∨
      (v z.c⁻¹<v z.x ∧
       v secondFiniteActualH.snd<v A*v B ∧ v secondFiniteActualH1.snd<v A*v B ∧
       ((v A=v trueParam ∧ v B=1) ∨
        (v trueParam<v A ∧ v B=1 ∧ v a<v A ∧ v z.f=v A ∧ v u.g<v B ∧ v b=v B) ∨
        (v A=v trueParam ∧ 1<v B ∧ v b<v B ∧ v u.g=v B ∧ v z.f<v A ∧ v a=v A) ∨
        (v trueParam<v A ∧ 1<v B ∧
          ((v a<v A ∧ v z.f=v A ∧ v u.g<v B ∧ v b=v B) ∨
           (v b<v B ∧ v u.g=v B ∧ v z.f<v A ∧ v a=v A))))))

theorem second_constant_reduced (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) (hd : secondV q secondOriginalEvenRow.d≤1)
    (ht : secondV q secondOriginalEvenRow.t≤1) (hc : 1<secondV q secondOriginalEvenRow.c)
    (h : secondConstantFrame q) : secondBoundedConstant q := by
  let z := secondOriginalEvenRow
  let v := secondV q
  obtain ⟨A,B,C⟩ := second_constant_scale q hd ht hc h
  obtain ⟨hx,hu⟩ := second_constant_bounded q hq ho A B C
  have h₁ := second_constant_difference_bound q hq ho A B C
  refine ⟨A,B,C,hx,hu,h₁,?_⟩
  rcases le_or_gt (v z.x) (v z.c⁻¹) with h'|h'
  · exact Or.inl h'
  obtain ⟨hH,hj⟩ := second_constant_x_larger q A B C.bounds C.lower h'
  refine Or.inr ⟨h',hH,hj,?_⟩
  obtain ⟨ha,hb⟩ := second_constant_no_opposite q hq ho A B C
  rcases second_constant_pure_alternative q hq A B C hH hj with
    h₂|⟨hA,hB,hα,hf,hg⟩|⟨hA,hB,hβ,hg,hf⟩|h₂
  · exact Or.inl h₂
  · exact Or.inr (Or.inl ⟨hA,hB,hα,hf,hg,hb hB hg⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hA,hB,hβ,hg,hf,ha hA hf⟩))
  exact Or.inr (Or.inr (Or.inr h₂))

/-- Disjoint high, quadratic and constant contributions after the full
quartic range has been excluded for odd-degree good primes. -/
def secondEscape (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  if v z.a≤1 ∧ v z.d≤1 ∧ v z.f≤1 then
    if v z.s≤max 1 (v z.t) then
      v z.t≤1 ∧ 1<v z.c ∧ secondBoundedConstant q
    else secondShiftControl q
  else True

/-- Project the nested valuation tests before specializing the branches.
The bound on the quartic is needed only after both earlier tests. -/
theorem escape_reduce {a b t c u v z shift : Prop}
    [Decidable a] [Decidable b] [Decidable t] [Decidable c]
    (k : a → b → t) (f : a → t → ¬c → u → v)
    (h : if a then (if b then (if t then (if c then False else u) else z) else shift)
      else True) :
    if a then (if b then t ∧ ¬c ∧ v else shift) else True := by
  split
  · rename_i ha
    rw [ite_eq_left ha] at h
    split
    · rename_i hb
      have ht := k ha hb
      rw [ite_eq_left hb,ite_eq_left ht] at h
      by_cases hc : c
      · rw [ite_eq_left hc] at h
        exact h.elim
      rw [ite_eq_right hc] at h
      exact ⟨ht,hc,f ha ht hc h⟩
    rename_i hb
    rwa [ite_eq_right hb] at h
  trivial

#print axioms escape_reduce

theorem second_escape_iff (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) :
    ¬actualUnscaledFinite src₂ familyTwo familyTwo_special q ↔ secondEscape q := by
  let v := secondV q
  let z := secondOriginalEvenRow
  constructor
  · intro hp
    have hr := (second_remaining_iff q hq ho).mp hp
    have k : (v z.a≤1 ∧ v z.d≤1 ∧ v z.f≤1) → v z.s≤max 1 (v z.t) → v z.t≤1 := by
      rintro ⟨ha,hd,hf⟩ hs
      apply le_of_not_gt
      intro ht
      rw [max_eq_right ht.le] at hs
      exact Nat.not_even_iff_odd.mpr ho (second_quartic_even q hq ha hd hf ht hs)
    have f : (v z.a≤1 ∧ v z.d≤1 ∧ v z.f≤1) → v z.t≤1 → ¬v z.c≤1 →
        secondConstantFrame q → secondBoundedConstant q :=
      fun h hi hn=>second_constant_reduced q hq ho h.2.1 hi (lt_of_not_ge hn)
    have res : if v z.a≤1 ∧ v z.d≤1 ∧ v z.f≤1 then
        (if v z.s≤max 1 (v z.t) then v z.t≤1 ∧ (¬v z.c≤1) ∧ secondBoundedConstant q
          else secondShiftControl q) else True :=
      escape_reduce (z:=(v z.t)^2≤v z.c) k f hr
    simp only [not_le] at res
    exact res
  intro hr hh
  obtain ⟨ha,hd,hf,hs,ht,hc,_⟩ := (second_eleven_finite_iff q).mp hh
  have high : v z.a≤1 ∧ v z.d≤1 ∧ v z.f≤1 := ⟨ha,hd,hf⟩
  unfold secondEscape at hr
  dsimp only at hr
  rw [ite_eq_left high,ite_eq_left (hs.trans (le_max_left 1 (v z.t)))] at hr
  exact hr.2.1.not_ge hc

def secondEscapeSet (ι : Fintype SecondActualPrime) : Finset SecondActualPrime := by
  classical
  letI := ι
  exact Finset.univ.filter fun q : SecondActualPrime =>
    secondGood q ∧ Odd (secondInertia q) ∧ secondEscape q

theorem secondEscapeSet_eq (ι : Fintype SecondActualPrime) :
    secondEscapeSet ι=secondOddPoles ι := by
  classical
  let _ := ι
  ext q
  rw [mem_secondOddPoles,secondEscapeSet,Finset.mem_filter,and_iff_right (Finset.mem_univ q)]
  constructor
  · rintro ⟨hq,ho,h⟩
    exact ⟨⟨hq,(second_escape_iff q hq ho).mpr h⟩,ho⟩
  rintro ⟨⟨hq,h⟩,ho⟩
  exact ⟨hq,ho,(second_escape_iff q hq ho).mp h⟩

theorem I₂_mod_escape (ι : Fintype SecondActualPrime) :
    I₂ ι % 2=(secondEscapeSet ι).card % 2 := by
  rw [secondEscapeSet_eq,I₂_mod_count]

#print axioms secondBoundedConstant
#print axioms second_constant_reduced
#print axioms secondEscape
#print axioms second_escape_iff
#print axioms secondEscapeSet
#print axioms secondEscapeSet_eq
#print axioms I₂_mod_escape

end
end MultiplicationBudget.BReflection.Semilinear

