import FirstPoleTiedFacesS
import FirstPoleTiedFrameWeights

/-! Use the first maximal coordinate at these weights to exhaust all six normalized choices. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

variable {K : Type} [Field K] [CharP K 31]

theorem bxsExcluded (k : Fin 6) (y : Fin 11 → K)
    (h : Reduced bxsW bxsRows bxsL bxsIdx bxsFixed k y) : False := by
  have e3 : y 3=14 := by
    simpa [bxsFixed] using h.fixed 3 (by decide)
  have e4 : y 4=11 := by
    simpa [bxsFixed] using h.fixed 4 (by decide)
  have e5 : y 5=1 := by
    simpa [bxsFixed] using h.fixed 5 (by decide)
  have e7 : y 7=0 := by
    simpa [bxsFixed] using h.fixed 7 (by decide)
  have e9 : y 9=5 := by
    simpa [bxsFixed] using h.fixed 9 (by decide)
  fin_cases k
  · exact reject_bxsa y h.chosen e3 e4 e5 e7 e9 h.eq
  · exact reject_bxsb y (h.before 0 (by decide)) h.chosen e3 e4 e5 e7 e9 h.eq
  · exact reject_bxsd y (h.before 0 (by decide)) (h.before 1 (by decide)) h.chosen e3 e4 e5 e7 e9 h.eq
  · exact reject_bxst y (h.before 0 (by decide)) (h.before 1 (by decide)) (h.before 2 (by decide)) e3 e4 e5 h.chosen e7 e9 h.eq
  · exact reject_bxsc y (h.before 0 (by decide)) (h.before 1 (by decide)) (h.before 2 (by decide)) e3 e4 e5 (h.before 3 (by decide)) e7 h.chosen e9 h.eq
  · exact reject_bxsr y (h.before 0 (by decide)) (h.before 1 (by decide)) (h.before 2 (by decide)) e3 e4 e5 (h.before 3 (by decide)) e7 (h.before 4 (by decide)) e9 h.chosen h.eq

#print axioms bxsExcluded

open IsLocalRing
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

omit [CharP K 31] in
theorem bxsProof (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 31]
    (w : Fin 11 → K) (bound : ∀ i,V (w i)≤1) (xs : w 5=1) (live : w 0≠0)
    (a : V (w 0)<1) (b : V (w 1)<1) (d : V (w 2)<1) (t : V (w 6)<1) (c : V (w 8)<1)
    (u : ground V (w 7)=0) (f : ground V (w 3)=14) (g : ground V (w 4)=11)
    (s : ground V (w 9)=5) (r : ground V (w 10)=0)
    (eq : ∀ j,evalTerms (topTable j) w=0) : False := by
  refine inspect V bxsW bxsRows bxsL bxsIdx bxsFixed bxsPositive bxsCover bxsLeast w
    ?_ ⟨0,live⟩ ?_ (fun i => eq (lastRow i)) bxsExcluded
  · intro i
    fin_cases i
    · exact a
    · exact b
    · exact d
    · exact t
    · exact c
    · exact (ground_iff V (bound 10)).mp r
  intro i hi
  refine ⟨bound i,?_⟩
  fin_cases i
  · exact ((by decide : bxsW 0≠0) hi).elim
  · exact ((by decide : bxsW 1≠0) hi).elim
  · exact ((by decide : bxsW 2≠0) hi).elim
  · simpa [bxsFixed] using f
  · simpa [bxsFixed] using g
  · simpa [bxsFixed] using (show ground V (w 5)=1 by rw [xs,ground_one])
  · exact ((by decide : bxsW 6≠0) hi).elim
  · simpa [bxsFixed] using u
  · exact ((by decide : bxsW 8≠0) hi).elim
  · simpa [bxsFixed] using s
  · exact ((by decide : bxsW 10≠0) hi).elim

#print axioms bxsProof
end
end MultiplicationBudget.BReflection.Balanced.Blowup
