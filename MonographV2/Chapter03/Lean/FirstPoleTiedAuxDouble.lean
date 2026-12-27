import FirstPoleTiedAuxLimits

/-! The reciprocal chart is impossible, by comparing the initial scale, its square, and the scale chosen from the five subordinate coordinates. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 12500000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem side_closed [IsAlgClosed K] (V : Valuation K Γ)
    [CharP (ResidueField V.valuationSubring) 31] (w : Fin 11 → K)
    (x : w 5=1) (small : ∀ i,i≠5 → V (w i)<1) (active : w 7≠0)
    (eq : ∀ j,evalTerms (sideTable j) w=0) : False := by
  have fixed (i : Fin 11) (h : esW i=0) : i=5 := by
    fin_cases i <;> first | rfl | contradiction
  have less (i : Fin 10) : V (w (esIdx i))<1 := by
    apply small
    fin_cases i <;> decide
  have unit (i : Fin 11) (h : esW i=0) : V (w i)≤1 := by
    rw [fixed i h,x,map_one]
  obtain ⟨k,ρ,s⟩ := select_scale V esW w esIdx esPositive esCover less unit ⟨9,active⟩
  have reduced : Reduced esW esRows esL esIdx esFixed k s.face := by
    refine ⟨s.at_one,s.before,?_,?_⟩
    · intro i hi
      rw [s.fixed i hi,fixed i hi,x,ground_one]
      change (1 : ResidueField V.valuationSubring)=((1:ℕ):ResidueField V.valuationSubring)
      exact Nat.cast_one.symm
    intro j
    exact one V esW (esL j) ρ s.nonzero s.small s.coord w s.unscale
      (esRows j) (esLeast j) (eq j)
  obtain ⟨i,a,b,f⟩ := force_g reduced
  subst k
  obtain ⟨l,μ,t⟩ := select_auxiliary s
  by_cases h : l=0
  · subst l
    exact last_absurd s t x eq a b f
  exact meet_absurd s t x eq (Fin.pos_of_ne_zero h)

#print axioms side_closed
end
end MultiplicationBudget.BReflection.Balanced.Blowup
