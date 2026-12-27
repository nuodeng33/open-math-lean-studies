import FirstPoleTiedFacesR
import FirstPoleTiedFrameWeights

/-! Use the first maximal coordinate at these weights to exhaust all six normalized choices. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

variable {K : Type} [Field K] [CharP K 31]

theorem bxrExcluded (k : Fin 6) (y : Fin 11 → K)
    (h : Reduced bxrW bxrRows bxrL bxrIdx bxrFixed k y) : False := by
  have e3 : y 3=11 := by
    simpa [bxrFixed] using h.fixed 3 (by decide)
  have e4 : y 4=14 := by
    simpa [bxrFixed] using h.fixed 4 (by decide)
  have e5 : y 5=1 := by
    simpa [bxrFixed] using h.fixed 5 (by decide)
  have e7 : y 7=0 := by
    simpa [bxrFixed] using h.fixed 7 (by decide)
  have e10 : y 10=5 := by
    simpa [bxrFixed] using h.fixed 10 (by decide)
  fin_cases k
  · exact reject_bxra y h.chosen e3 e4 e5 e7 e10 h.eq
  · exact reject_bxrb y (h.before 0 (by decide)) h.chosen e3 e4 e5 e7 e10 h.eq
  · exact reject_bxrd y (h.before 0 (by decide)) (h.before 1 (by decide)) h.chosen e3 e4 e5 e7 e10 h.eq
  · exact reject_bxrt y (h.before 0 (by decide)) (h.before 1 (by decide)) (h.before 2 (by decide)) e3 e4 e5 h.chosen e7 e10 h.eq
  · exact reject_bxrc y (h.before 0 (by decide)) (h.before 1 (by decide)) (h.before 2 (by decide)) e3 e4 e5 (h.before 3 (by decide)) e7 h.chosen e10 h.eq
  · exact reject_bxrs y (h.before 0 (by decide)) (h.before 1 (by decide)) (h.before 2 (by decide)) e3 e4 e5 (h.before 3 (by decide)) e7 (h.before 4 (by decide)) h.chosen e10 h.eq

#print axioms bxrExcluded

open IsLocalRing
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

omit [CharP K 31] in
theorem bxrProof (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 31]
    (w : Fin 11 → K) (bound : ∀ i,V (w i)≤1) (xs : w 5=1) (live : w 0≠0)
    (a : V (w 0)<1) (b : V (w 1)<1) (d : V (w 2)<1) (t : V (w 6)<1) (c : V (w 8)<1)
    (u : ground V (w 7)=0) (f : ground V (w 3)=11) (g : ground V (w 4)=14)
    (s : ground V (w 9)=0) (r : ground V (w 10)=5)
    (eq : ∀ j,evalTerms (topTable j) w=0) : False := by
  refine inspect V bxrW bxrRows bxrL bxrIdx bxrFixed bxrPositive bxrCover bxrLeast w
    ?_ ⟨0,live⟩ ?_ (fun i => eq (lastRow i)) bxrExcluded
  · intro i
    fin_cases i
    · exact a
    · exact b
    · exact d
    · exact t
    · exact c
    · exact (ground_iff V (bound 9)).mp s
  intro i hi
  refine ⟨bound i,?_⟩
  fin_cases i
  · exact ((by decide : bxrW 0≠0) hi).elim
  · exact ((by decide : bxrW 1≠0) hi).elim
  · exact ((by decide : bxrW 2≠0) hi).elim
  · simpa [bxrFixed] using f
  · simpa [bxrFixed] using g
  · simpa [bxrFixed] using (show ground V (w 5)=1 by rw [xs,ground_one])
  · exact ((by decide : bxrW 6≠0) hi).elim
  · simpa [bxrFixed] using u
  · exact ((by decide : bxrW 8≠0) hi).elim
  · exact ((by decide : bxrW 9≠0) hi).elim
  · simpa [bxrFixed] using r

#print axioms bxrProof
end
end MultiplicationBudget.BReflection.Balanced.Blowup
