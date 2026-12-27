import FirstPeakOcticLabelsTied
import FirstPeakOcticLabelsForm
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! A common odd residue field contains the physical labels and the small representative of the incoming direction. No surjectivity of the larger residue field is needed. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open Polynomial
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 42000

open IsLocalRing
variable {K E : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    {A : ValuationSubring K} {φ : E →+* ResidueField A}
    {v : Fin 31 → K} {y : Fin 31 → E} {L a b : K}

def Sees (A : ValuationSubring K) (φ : E →+* ResidueField A) (x : K) (j : E) : Prop :=
  ∃ r : A, A.subtype r=x ∧ residue A r=φ j

structure Context (A : ValuationSubring K) (φ : E →+* ResidueField A)
    (y : Fin 31 → E) (v : Fin 31 → K) (L a b : K) : Prop where
  ind : AlgebraicIndependent ℚ y
  odd : Odd (Module.finrank ↥(IntermediateField.adjoin ℚ (Set.range y)) E)
  labels : ∀ i, Sees A φ (v i) (y i)
  mixed : Sees A φ (a*b) (-(m27 y)/120)
  small : A.valuation L<1
  physical : A.valuation a≤1 → ∃ x, Sees A φ a x

omit [CharZero K] [CharZero E] in
theorem vanishing {x : K} (h : A.valuation x<1) : Sees A φ x 0 := by
  let r : A := ⟨x,(A.valuation_le_one_iff _).mp h.le⟩
  refine ⟨r,rfl,?_⟩
  rw [map_zero,residue_eq_zero_iff,A.valuation_lt_one_iff]
  exact h

omit [CharZero K] [CharZero E] in
theorem key {u w r c : K} {x : E} (s : A.valuation r<1)
    (l : Sees A φ (c*u) x) (g : x≠0) (h : ∃ y : A, c*w=r*A.subtype y) :
    A.valuation w<A.valuation u := by
  let v := A.valuation
  obtain ⟨p,ep,mp⟩ := l
  obtain ⟨q,eq⟩ := h
  have j : v (A.subtype p)=1 := by
    apply ((A.valuation_le_one_iff _).mpr p.property).eq_of_not_lt
    intro t
    have r0 : residue A p=0 := by
      rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
      exact t
    exact g (φ.injective (mp.symm.trans (r0.trans (map_zero _).symm)))
  have k : v (c*w)<v (c*u) := by
    rw [←ep,j,eq,map_mul]
    exact (mul_le_of_le_one_right zero_le
      ((A.valuation_le_one_iff _).mpr q.property)).trans_lt s
  rw [map_mul,map_mul] at k
  exact lt_of_not_ge (fun u0 => k.not_ge (mul_le_mul_of_nonneg_left u0 zero_le))

#print axioms Context
#print axioms vanishing
#print axioms key
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
