import FirstPoleTiedTerminalMain

/-! The t pivot gives a contradiction for both valuations of the free u coordinate. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {R S : K} [CharP (ResidueField V.valuationSubring) 31]

theorem exclude_qtab (p : Chart V true true R S z)
    (t : z 6=1) (a : z 0=1) (b : z 1=1)
    (d : V (z 2)<1) (x : V (z 5)<1) (c : 1<V (z 8))
    (f : V (z 3)<1) (g : V (z 4)<1) (s : V (z 9)<1) (r : V (z 10)<1) : False := by
  refine no_end_point V (topPoint R S z) t ?_ c p.nonS (topEquations _ (top_system_zero a b p.eq))
  intro i h6 h7 h8
  fin_cases i
  · exact p.t
  · exact p.r
  · exact d
  · exact f
  · exact g
  · exact x
  · exact (h6 rfl).elim
  · exact (h7 rfl).elim
  · exact (h8 rfl).elim
  · exact s
  · exact r

#print axioms exclude_qtab
end
end MultiplicationBudget.BReflection.Balanced.Blowup
