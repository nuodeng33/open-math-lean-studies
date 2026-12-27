import FirstPeakOcticLabelsContext
import Mathlib.Tactic.Ring

/-! Recover the product of normalized directions from the exact high coefficient. Only this argument uses the mixed relation. The remaining hypotheses allow either coordinate to be unbounded. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
open Polynomial
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 42000

open IsLocalRing
variable {K E : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {φ : E →+* ResidueField A} {v : Fin 31 → K} {y : Fin 31 → E} {a b : K}

theorem see_mixed (infield : ∀ i, Sees A φ (v i) (y i))
    (fit : A.valuation (a*b)≤1) (sm : A.valuation (120*a*b+m27 v)<1) :
    Sees A φ (a*b) (-(m27 y)/120) := by
  let z : A := ⟨a*b,(A.valuation_le_one_iff _).mp fit⟩
  obtain ⟨r,er,rr⟩ := infield 27
  obtain ⟨s,es,rs⟩ := infield 29
  obtain ⟨t,et,rt⟩ := infield 30
  have j : A.valuation (8:K)≤1 := (A.valuation_le_one_iff _).mpr (ofNat_mem A 8)
  have e : residue A (960*z+8*r-7*s*t)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype (960*z+8*r-7*s*t))<1
    simp only [map_sub,map_add,map_mul,map_ofNat,er,es,et,show A.subtype z=a*b from rfl]
    rw [show 960*(a*b)+8*v 27-7*v 29*v 30=8*(120*a*b+m27 v) by unfold m27;ring,map_mul]
    exact (mul_le_of_le_one_left zero_le j).trans_lt sm
  refine ⟨z,rfl,?_⟩
  simp only [map_sub,map_add,map_mul,map_ofNat,rr,rs,rt] at e
  simp only [m27,map_div₀,map_neg,map_sub,map_mul,map_ofNat]
  linear_combination e/960

#print axioms see_mixed
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Label
