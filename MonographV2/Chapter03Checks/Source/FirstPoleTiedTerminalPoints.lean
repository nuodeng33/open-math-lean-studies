import FirstPoleTiedTerminalOne

/-! At the first pivot both roots of the quadratic contradict the four remaining rows. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 11800000

variable {K : Type} [Field K] [CharP K 31]

theorem Nine.exclude4 {w : Fin 11 → K} (s : Nine w) (ha : w 0=1)
    (rel : w 1=5-6*w 2) (hd : w 2=4) : False := by
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have hh : w 1=12 := by linear_combination rel-6*hd-hp
  have e5 := s.e5
  have e6 := s.e6
  have e7 := s.e7
  have e8 := s.e8
  rw [ha,hh,hd] at e5 e6 e7 e8
  rw [s.product_zero] at e7
  apply Endpoint.exclude_four (f:=w 3) (g:=w 4) (c:=w 8)
  · linear_combination e5 - (312)*hp
  · linear_combination e6 - (99)*hp
  · linear_combination e7 - (132)*hp
  · linear_combination e8 - (99*w 3 + 168*w 4)*hp

#print axioms Nine.exclude4

theorem Nine.exclude5 {w : Fin 11 → K} (s : Nine w) (ha : w 0=1)
    (rel : w 1=5-6*w 2) (hd : w 2=5) : False := by
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have hh : w 1=6 := by linear_combination rel-6*hd-hp
  have e5 := s.e5
  have e6 := s.e6
  have e7 := s.e7
  have e8 := s.e8
  rw [ha,hh,hd] at e5 e6 e7 e8
  rw [s.product_zero] at e7
  apply Endpoint.exclude_five (f:=w 3) (g:=w 4) (c:=w 8)
  · linear_combination e5 - (236)*hp
  · linear_combination e6 - (85)*hp
  · linear_combination e7 - (82)*hp
  · linear_combination e8 - (85*w 3 + 141*w 4)*hp

#print axioms Nine.exclude5

theorem Nine.exclude {w : Fin 11 → K} (s : Nine w) (ha : w 0=1) : False := by
  obtain ⟨hh,hd|hd⟩ := s.pivot ha
  · exact s.exclude5 ha hh hd
  · exact s.exclude4 ha hh hd

#print axioms Nine.exclude
end
end MultiplicationBudget.BReflection.Balanced.Blowup
