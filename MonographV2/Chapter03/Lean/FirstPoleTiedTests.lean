import FirstPoleTiedRoot

/-! The only charts that require more than a first-row contradiction or an immediate ideal certificate. Smallness always refers to the actual chosen place. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000


open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K}

inductive Corner (V : Valuation K Γ) (z : Fin 11 → K) : Bool → Bool → Prop where
  | main (a : z 0=1) (o : ∃ j,V (z (oddIdx j))=1) : Corner V z false false
  | mb (a : V (z 0)<1) (b : z 1=1) (u : V (z 7)≤1) : Corner V z false false
  | nab (a : z 0=1) (b : z 1=1) (u : V (z 7)≤1) : Corner V z true false
  | pdb (d : z 2=1) (b : z 1=1) (u : V (z 7)≤1) : Corner V z false true
  | qtab (t : z 6=1) (a : z 0=1) (b : z 1=1)
      (d : V (z 2)<1) (x : V (z 5)<1) (c : 1<V (z 8))
      (f : V (z 3)<1) (g : V (z 4)<1) (s : V (z 9)<1) (r : V (z 10)<1) :
      Corner V z true true
  | qxab (x : z 5=1) (a : z 0=1) (b : z 1=1)
      (d : V (z 2)<1) (u : V (z 7)≤1) (t : V (z 6)<1) (c : V (z 8)<1) :
      Corner V z true true
  | qxar (x : z 5=1) (a : z 0=1) (r : z 10=1)
      (d : V (z 2)<1) (b : V (z 1)<1) (g : V (z 4)<1) (u : 1<V (z 7))
      (f : V (z 3)<1) (t : V (z 6)<1) (c : V (z 8)<1) (s : V (z 9)<1) :
      Corner V z true true
  | qxsb (x : z 5=1) (s : z 9=1) (b : z 1=1)
      (d : V (z 2)<1) (a : V (z 0)<1) (f : V (z 3)<1) (u : 1<V (z 7))
      (g : V (z 4)<1) (t : V (z 6)<1) (c : V (z 8)<1) (r : V (z 10)<1) :
      Corner V z true true

theorem pole_true {w : K} (b : hasPole V w=true) : 1<V w := of_decide_eq_true b
theorem pole_false {w : K} (b : hasPole V w=false) : V w≤1 :=
  le_of_not_gt (of_decide_eq_false b)

theorem picture_one {i : Fin 11} (a : i≠7) (b : i≠8) (e : z i=1) :
    picture V z i=1 := by rw [picture_at z i a b,e,ground_one]

theorem picture_zero {i : Fin 11} (a : i≠7) (b : i≠8) (e : V (z i)<1) :
    picture V z i=0 := by rw [picture_at z i a b,ground_small V e]

theorem pole_u (e : hasPole V (z 7)=true) : picture V z 7=1 := by rw [picture_u,e];rfl
theorem pole_c (e : hasPole V (z 8)=true) : picture V z 8=1 := by rw [picture_c,e];rfl

theorem small_c (e : hasPole V (z 8)=false) (y : picture V z 8=0) : V (z 8)<1 := by
  rw [picture_c,e] at y
  exact (ground_iff V (pole_false e)).mp y

theorem small_coord {h s : Bool} {R S : K} (p : Chart V h s R S z)
    {i : Fin 11} (a : i≠7) (b : i≠8) (y : picture V z i=0) : V (z i)<1 := by
  rw [picture_at z i a b] at y
  exact (ground_iff V (p.bound i a b)).mp y

#print axioms pole_true
#print axioms pole_false
#print axioms picture_one
#print axioms picture_zero
#print axioms pole_u
#print axioms pole_c
#print axioms small_c
#print axioms small_coord
end
end MultiplicationBudget.BReflection.Balanced
