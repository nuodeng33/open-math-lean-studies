namespace OrbitPencil

theorem tripleRamification (a b : Nat) (sum : a+2*b=4)
    (even : 2 ∣ a+b) :
    (a=4 ∧ b=0) ∨ (a=0 ∧ b=2) := by omega

theorem standard (regular sign standard : Nat)
    (old : regular=1) (quotient : regular + standard=2)
    (upper : regular+sign+2*standard≤3) :
    regular=1 ∧ standard=1 ∧ sign=0 := by omega

theorem closedForm (a b regular sign std : Nat)
    (sum : a+2*b=4) (even : 2 ∣ a+b) (old : regular=1)
    (quotient : regular+std=2)
    (four : a=4 → regular+sign+2*std≤3)
    (cyclic : b=2 → regular+sign+2*std≤3) :
    regular=1 ∧ std=1 ∧ sign=0 := by
  apply standard regular sign std old quotient
  rcases tripleRamification a b sum even with r | r
  · exact four r.1
  · exact cyclic r.2

theorem unstable (a b : Int) (deg : a+b=3) (maximal : 2 ≤ b)
    (nonzero : 0 ≤ 2*a-b) : a=1 ∧ b=2 := by omega

theorem parameters (a b N : Int) (deg : a+b=3) (maximal : 2 ≤ b)
    (nonzero : 0 ≤ 2*a-b) (dim : N ≤ 1+a+b+(2*b-a)-3+1) :
    N<6 := by have := unstable a b deg maximal nonzero; omega

end OrbitPencil