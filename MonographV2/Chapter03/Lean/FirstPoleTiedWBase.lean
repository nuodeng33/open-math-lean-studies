import FirstPoleTiedRowOps

/-! Move the two small scales into the coordinates occupied by the two unit pivots. In the first chart the triangular change of rows retains the square of the middle scale. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

def topPoint {K : Type} (H S : K) (w : Fin 11 → K) : Fin 11 → K :=
  ![S,H,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9,w 10]

def topTerm (t : Term) : Term := ⟨t.c,![powerS t.e,powerH t.e,t.e 2,t.e 3,t.e 4,t.e 5,t.e 6,t.e 7,t.e 8,t.e 9,t.e 10]⟩

def topRow (j : Fin 11) : List Term := (terms j).map topTerm

theorem top_value {K : Type} [CommRing K] {H S : K} {w : Fin 11 → K}
    (p : w 0=1) (q : w 1=1) (t : Term) :
    termEval (topPoint H S w) (topTerm t) = liftTerm H S w t := by
  rw [liftTerm,termEval_explicit,termEval_explicit]
  change (t.c:K)*S^(powerS t.e)*H^(powerH t.e)*w 2^(t.e 2)*w 3^(t.e 3)*w 4^(t.e 4)*w 5^(t.e 5)*w 6^(t.e 6)*w 7^(t.e 7)*w 8^(t.e 8)*w 9^(t.e 9)*w 10^(t.e 10)=_
  rw [p,q,one_pow,one_pow]
  ring

theorem top_zero {K : Type} [CommRing K] {H S : K} {w : Fin 11 → K}
    (p : w 0=1) (q : w 1=1) (h : ∀ j,liftRow H S w j=0) (j : Fin 11) :
    evalTerms (topRow j) (topPoint H S w)=0 := by
  rw [←h j,evalTerms,topRow,liftRow,List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left (fun t _ => top_value p q t)

#print axioms top_value
#print axioms top_zero

def sidePoint {K : Type} (H S : K) (w : Fin 11 → K) : Fin 11 → K :=
  ![w 0,H,w 2,w 3,w 4,w 5,w 6,w 7,w 8,S,w 10]

def sideTerm (t : Term) : Term := ⟨t.c,![t.e 0,powerH t.e,t.e 2,t.e 3,t.e 4,t.e 5,t.e 6,t.e 7,t.e 8,powerS t.e,t.e 10]⟩

def sideRow (j : Fin 11) : List Term := (terms j).map sideTerm

theorem side_value {K : Type} [CommRing K] {H S : K} {w : Fin 11 → K}
    (p : w 9=1) (q : w 1=1) (t : Term) :
    termEval (sidePoint H S w) (sideTerm t) = liftTerm H S w t := by
  rw [liftTerm,termEval_explicit,termEval_explicit]
  change (t.c:K)*w 0^(t.e 0)*H^(powerH t.e)*w 2^(t.e 2)*w 3^(t.e 3)*w 4^(t.e 4)*w 5^(t.e 5)*w 6^(t.e 6)*w 7^(t.e 7)*w 8^(t.e 8)*S^(powerS t.e)*w 10^(t.e 10)=_
  rw [p,q,one_pow,one_pow]
  ring

theorem side_zero {K : Type} [CommRing K] {H S : K} {w : Fin 11 → K}
    (p : w 9=1) (q : w 1=1) (h : ∀ j,liftRow H S w j=0) (j : Fin 11) :
    evalTerms (sideRow j) (sidePoint H S w)=0 := by
  rw [←h j,evalTerms,sideRow,liftRow,List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left (fun t _ => side_value p q t)

#print axioms side_value
#print axioms side_zero

def scaleSix (p : Fin 11 → List Term) :=
  p 6 ++ Central.multiple 2 (Central.variableTimes 0 (p 4))
def scaleSeven (p : Fin 11 → List Term) :=
  p 7 ++ Central.multiple 2 (scaleSix p) ++ Central.multiple 2 (p 5) ++
    Central.multiple (-3) (Central.variableTimes 0 (p 4)) ++
    Central.multiple 2 (Central.variableTimes 2 (p 4))

def topSystem : Fin 11 → List Term :=
  ![topRow 0,topRow 1,topRow 2,topRow 3,topRow 4,topRow 5,scaleSix topRow,
    scaleSeven topRow,topRow 8,topRow 9,topRow 10]

theorem top_system_zero {K : Type} [CommRing K] {H S : K} {w : Fin 11 → K}
    (p : w 0=1) (q : w 1=1) (h : ∀ j,liftRow H S w j=0) :
    ∀ j,evalTerms (topSystem j) (topPoint H S w)=0 := by
  have e := top_zero p q h
  have h6 : evalTerms (scaleSix topRow) (topPoint H S w)=0 := by
    rw [scaleSix,Central.joined,Central.multiplied,Central.raised,e,e,mul_zero,mul_zero,add_zero]
  have h7 : evalTerms (scaleSeven topRow) (topPoint H S w)=0 := by
    simp only [scaleSeven,Central.joined,Central.multiplied,Central.raised,e,h6,mul_zero,add_zero]
  intro j
  fin_cases j
  · exact e 0
  · exact e 1
  · exact e 2
  · exact e 3
  · exact e 4
  · exact e 5
  · exact h6
  · exact h7
  · exact e 8
  · exact e 9
  · exact e 10

#print axioms top_system_zero
end
end MultiplicationBudget.BReflection.Balanced.Blowup
