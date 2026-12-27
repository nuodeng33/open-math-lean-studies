import FirstPoleTiedAuxChoice
import FirstPoleTiedAuxMeet

/-! If the second scale is strictly larger than the first scale squared, the common leading rows contradict its pivot. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 14000000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  {V : Valuation K Γ} {w : Fin 11 → K} {ρ μ : K} {k : Fin 6}


theorem inner_one (s : AxisScale V esW w esIdx 5 ρ)
    (t : AxisScale V auxW (auxiliary s) auxIdx k μ) (x : w 5=1) :
    (residue V.valuationSubring ∘ inner s t) 4=1 ∧
    (residue V.valuationSubring ∘ inner s t) 5=1 := by
  simp only [Function.comp_apply,inner_at_zero s t 4 rfl,inner_at_zero s t 5 rfl]
  refine ⟨s.at_one,?_⟩
  change s.face 5=1
  rw [s.fixed 5 rfl,x,ground_one]

theorem meet_absurd [IsAlgClosed K] [CharP (ResidueField V.valuationSubring) 31]
    (s : AxisScale V esW w esIdx 5 ρ) (t : AxisScale V auxW (auxiliary s) auxIdx k μ)
    (x : w 5=1) (eq : ∀ j,evalTerms (sideTable j) w=0) (pos : 0<k) : False := by
  have e : V (ρ^2/μ)<1 := by
    have e := t.prior 0 pos
    change V (ρ^2/μ^1)<1 at e
    rwa [pow_one] at e
  obtain ⟨a,b,na,nb,ha,hb,fact⟩ := factor_scales V ρ μ s.nonzero t.nonzero t.small e
  have rep (i : Fin 11) : w i=a^(esW i)*b^(cubicW i)*(inner s t i:K) := by
    rw [inner_factor s t i,degrees i,fact]
  let y := residue V.valuationSubring ∘ inner s t
  have eqs (i : Fin 7) : evalTerms (sharedRows i) y=0 :=
    two V esW cubicW (esL (lastRow i)) (cubicL i) a b na nb ha hb (inner s t) w rep
      (cubicRows i) (esLeast (lastRow i)) (cubicLeast i) (eq (lastRow i))
  obtain ⟨g,xs⟩ := inner_one s t x
  obtain ⟨d,u,c,h,r⟩ := shared_zero y g xs eqs
  have ne : auxIdx k≠0 := by fin_cases k <;> first | exact (lt_irrefl _ pos).elim | decide
  have live : y (auxIdx k)=1 := by
    change residue V.valuationSubring (inner s t (auxIdx k))=1
    rw [inner,ite_eq_right ne]
    exact t.at_one
  have z : y (auxIdx k)=0 := by
    fin_cases k
    · exact (lt_irrefl _ pos).elim
    · exact d
    · exact u
    · exact c
    · exact h
    · exact r
  exact zero_ne_one (z.symm.trans live)

#print axioms inner_one
#print axioms meet_absurd
end
end MultiplicationBudget.BReflection.Balanced.Blowup
