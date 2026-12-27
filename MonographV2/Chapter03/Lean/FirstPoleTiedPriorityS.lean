import FirstPoleTiedPriorityRead
import FirstPoleTiedLevelsF

/-! The first four leading forms force the proportions relative to g. The odd-scale term in the first and fourth equations is retained. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 17000000

open Sparse
variable {K : Type} [Field K] [CharP K 31]

omit [CharP K 31] in
theorem read_side0 (w : Fin 11 → K) : read (vec 1 1 w) [(1,-1620),(64,-1620)]=(-1620)*w 0 + (-1620)*w 1 := by
  change ((-1620:ℤ):K)*(w 0^1*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-1620:ℤ):K)*(w 0^0*(w 1^1*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)=_
  push_cast
  ring
#print axioms read_side0


omit [CharP K 31] in
theorem read_side1 (w : Fin 11 → K) : read (vec 1 1 w) [(262144,81),(4398046511104,-81)]=81*w 3 + (-81)*w 7 := by
  change ((81:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^1*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-81:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^1*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)=_
  push_cast
  ring
#print axioms read_side1


omit [CharP K 31] in
theorem read_side2 (w : Fin 11 → K) : read (vec 1 1 w) [(16777216,81),(4398046511104,-648)]=81*w 4 + (-648)*w 7 := by
  change ((81:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-648:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^1*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)=_
  push_cast
  ring
#print axioms read_side2


omit [CharP K 31] in
theorem read_side3 (w : Fin 11 → K) : read (vec 1 1 w) [(1,-4860),(64,-1620),(262144,243),(4398046511104,405)]=(-4860)*w 0 + (-1620)*w 1 + 243*w 3 + 405*w 7 := by
  change ((-4860:ℤ):K)*(w 0^1*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-1620:ℤ):K)*(w 0^0*(w 1^1*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((243:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^1*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((405:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^1*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)))=_
  push_cast
  ring
#print axioms read_side3


theorem proportions (y : Fin 11 → K) (x : y 5=1)
    (h : ∀ i,evalTerms (lowest esW (esL i) (esRows i)) y=0) :
    y 0=7*y 4 ∧ y 1= -7*y 4 ∧ y 3=4*y 4 ∧ y 4=8*y 7 := by
  let w := y
  have hm : Fix.valid ⟨[],[5]⟩ (vec 1 1 w) := by
    constructor
    · simp
    intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact x
  have e0 := read_special _ w _ hm (h 0) (q:=[(1,-1620),(64,-1620)])
    (by decide +kernel) (by decide +kernel)
  rw [read_side0] at e0
  have e1 := read_special _ w _ hm (h 1) (q:=[(262144,81),(4398046511104,-81)])
    (by decide +kernel) (by decide +kernel)
  rw [read_side1] at e1
  have e2 := read_special _ w _ hm (h 2) (q:=[(16777216,81),(4398046511104,-648)])
    (by decide +kernel) (by decide +kernel)
  rw [read_side2] at e2
  have e3 := read_special _ w _ hm (h 3) (q:=[(1,-4860),(64,-1620),(262144,243),(4398046511104,405)])
    (by decide +kernel) (by decide +kernel)
  rw [read_side3] at e3
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have ab : w 0+w 1=0 := by linear_combination (-4)*e0-209*(w 0+w 1)*hp
  have fu : w 3-w 7=0 := by linear_combination 18*e1-47*(w 3-w 7)*hp
  have gu : w 4-8*w 7=0 := by linear_combination 18*e2-47*(w 4-8*w 7)*hp
  have lin : -60*w 0-20*w 1+3*w 3+5*w 7=0 := by
    linear_combination 18*e3-47*(-60*w 0-20*w 1+3*w 3+5*w 7)*hp
  have key : 40*w 0-w 4=0 := by linear_combination -lin-20*ab+3*fu-gu
  have a : w 0=7*w 4 := by linear_combination 7*key-9*w 0*hp
  have b : w 1= -7*w 4 := by linear_combination ab-a
  have f : w 3=4*w 4 := by linear_combination fu-4*gu-w 7*hp
  exact ⟨a,b,f,sub_eq_zero.mp gu⟩

#print axioms proportions
end
end MultiplicationBudget.BReflection.Balanced.Blowup
