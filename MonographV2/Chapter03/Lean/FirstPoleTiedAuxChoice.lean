import FirstPoleTiedAuxPowers
import FirstPoleTiedPivotF
import FirstPoleTiedLevelsT

/-! The auxiliary scale compares the five remaining coordinates with the square of the first scale. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 11000000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {V : Valuation K Γ} {w : Fin 11 → K} {ρ μ : K} {k : Fin 6}


def shiftW : Fin 11 → ℕ := ![0,0,1,0,0,0,2,0,3,4,1]
def auxW (i : Fin 11) := if i=0 then 1 else shiftW i
def auxIdx : Fin 6 → Fin 11 := ![0,2,6,8,9,10]

theorem auxPositive : ∀ i,0<auxW (auxIdx i) := by decide +kernel
theorem auxCover : ∀ i,0<auxW i → ∃ j,auxIdx j=i := by decide +kernel
theorem degrees : ∀ i,cubicW i=esW i+2*shiftW i := by decide +kernel

def auxiliary (s : AxisScale V esW w esIdx 5 ρ) (i : Fin 11) : K :=
  if i=0 then ρ^2 else (s.coord i:K)

theorem select_auxiliary [IsAlgClosed K] (s : AxisScale V esW w esIdx 5 ρ) :
    ∃ k μ,AxisScale V auxW (auxiliary s) auxIdx k μ := by
  apply select_scale V auxW (auxiliary s) auxIdx auxPositive auxCover
  · intro j
    fin_cases j
    · change V (ρ^2)<1
      exact small_square V s.small
    · exact s.prior 0 (by decide)
    · exact s.prior 1 (by decide)
    · exact s.prior 2 (by decide)
    · exact s.prior 3 (by decide)
    · exact s.prior 4 (by decide)
  · intro i hi
    have ne : i≠0 := fun h => by subst i; contradiction
    rw [auxiliary,ite_eq_right ne]
    exact (s.coord i).property
  · exact ⟨0,pow_ne_zero 2 s.nonzero⟩

def inner (s : AxisScale V esW w esIdx 5 ρ)
    (t : AxisScale V auxW (auxiliary s) auxIdx k μ) (i : Fin 11) : V.valuationSubring :=
  if i=0 then s.coord i else t.coord i

theorem inner_at_zero (s : AxisScale V esW w esIdx 5 ρ)
    (t : AxisScale V auxW (auxiliary s) auxIdx k μ) (i : Fin 11) (h : shiftW i=0) :
    inner s t i=s.coord i := by
  by_cases hi : i=0
  · exact ite_eq_left hi
  rw [inner,ite_eq_right hi]
  apply Subtype.ext
  change auxiliary s i/μ^(auxW i)=(s.coord i:K)
  rw [auxiliary,auxW,ite_eq_right hi,ite_eq_right hi,h,pow_zero,div_one]

theorem inner_factor (s : AxisScale V esW w esIdx 5 ρ)
    (t : AxisScale V auxW (auxiliary s) auxIdx k μ) (i : Fin 11) :
    w i=ρ^(esW i)*μ^(shiftW i)*(inner s t i:K) := by
  rw [s.unscale i,mul_assoc]
  by_cases hi : i=0
  · subst i
    rw [inner_at_zero s t 0 rfl,show shiftW 0=0 from rfl,pow_zero,one_mul]
  have ht := t.unscale i
  rw [auxiliary,auxW,ite_eq_right hi,ite_eq_right hi] at ht
  rw [inner,ite_eq_right hi]
  exact congrArg (ρ^(esW i)*·) ht

#print axioms degrees
#print axioms select_auxiliary
#print axioms inner_at_zero
#print axioms inner_factor
end
end MultiplicationBudget.BReflection.Balanced.Blowup
