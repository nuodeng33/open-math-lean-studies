import FirstPoleTiedTerminalOne

/-! When the first scaled coordinate vanishes, the other eight coordinates of positive weight vanish too. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 12000000

variable {K : Type} [Field K] [CharP K 31]

theorem Nine.vanish {w : Fin 11 → K} (s : Nine w) (a : w 0=0) :
    ∀ i,w (endIdx i)=0 := by
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have xi := s.product_zero
  have p := s.e0
  have l := s.e4
  rw [a] at p l
  have u : w 1+6*w 2=0 := by linear_combination 14*l-(9*w 1+12*w 2)*hp
  have d2 : w 2^2=0 := by
    linear_combination -8*p+176*w 2*u-33*w 2^2*hp
  have d : w 2=0 := by
    by_contra ne
    exact pow_ne_zero 2 ne d2
  have h : w 1=0 := by simpa [d] using u
  have p5 := s.e5
  have p6 := s.e6
  have p7 := s.e7
  rw [a,h,d] at p5 p6 p7
  obtain ⟨f,g,c⟩ := Endpoint.homogeneous_zero (f:=w 3) (g:=w 4) (c:=w 8)
    (by linear_combination p5) (by linear_combination p6) (by linear_combination p7)
  have p2 := s.e2
  have p3 := s.e3
  rw [c] at p2 p3
  have z : w 9=0 := by linear_combination 16*p2-w 9*hp
  have r : w 10=0 := by linear_combination 16*p3-w 10*hp
  intro i
  fin_cases i
  · exact a
  · exact h
  · exact d
  · exact f
  · exact g
  · exact xi
  · exact c
  · exact z
  · exact r

#print axioms Nine.vanish
end
end MultiplicationBudget.BReflection.Balanced.Blowup
