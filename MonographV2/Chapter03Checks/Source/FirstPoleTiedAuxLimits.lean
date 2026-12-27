import FirstPoleTiedAuxJoint
import FirstPoleTiedFaceEnd

/-! At equality of the two scales the last seven rows give the archived cubic ideal. The reciprocal coordinate drops out of these rows. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 28000000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {V : Valuation K Γ} {w : Fin 11 → K} {ρ μ : K} {k : Fin 6}


def wipeSeven (i : Fin 11) : Bool := decide (i=7)

theorem unusedSeven (j : Fin 7) : avoids wipeSeven (cubicInitial j)=true := by
  fin_cases j <;> decide +kernel

theorem last_absurd [CharP (ResidueField V.valuationSubring) 31]
    (s : AxisScale V esW w esIdx 5 ρ) (t : AxisScale V auxW (auxiliary s) auxIdx 0 μ)
    (x : w 5=1) (eq : ∀ j,evalTerms (sideTable j) w=0)
    (a : s.face 0=7) (b : s.face 1= -7) (f : s.face 3=4) : False := by
  have same : μ=ρ^2 := by
    have pow := t.exact_power
    change μ^1=ρ^2 at pow
    rwa [pow_one] at pow
  have rep (i : Fin 11) : w i=ρ^(cubicW i)*(inner s t i:K) := by
    rw [inner_factor s t i,degrees i,pow_add,pow_mul]
    exact congrArg (fun z => ρ^(esW i)*z^(shiftW i)*(inner s t i:K)) same
  let y := residue V.valuationSubring ∘ inner s t
  have start (i : Fin 11) (hi : shiftW i=0) : y i=s.face i := by
    change residue V.valuationSubring (inner s t i)=_
    rw [inner_at_zero s t i hi]
    rfl
  obtain ⟨g,xs⟩ := inner_one s t x
  let v : Fin 11 → ResidueField V.valuationSubring := fun i => if i=7 then 0 else y i
  refine reject_end3 v ((start 0 rfl).trans a) ((start 1 rfl).trans b)
    ((start 3 rfl).trans f) g xs rfl ?_
  intro j
  rw [erase_unused wipeSeven _ (unusedSeven j) y v (by
    intro i hi
    have ne : i≠7 := of_decide_eq_false hi
    exact ite_eq_right ne)]
  exact one V cubicW (cubicL j) ρ s.nonzero s.small (inner s t) w rep
    (cubicRows j) (cubicLeast j) (eq (lastRow j))

#print axioms unusedSeven
#print axioms last_absurd
end
end MultiplicationBudget.BReflection.Balanced.Blowup
