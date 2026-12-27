import FirstPoleTiedPriorityRead
import FirstPoleTiedLevelsT
import FirstPoleTiedLevelsF

/-! On the common face, five of the seven equations already annihilate all later coordinates. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 39000000

open Sparse
variable {K : Type} [Field K] [CharP K 31]

def sharedRows (i : Fin 7) :=
  both esW cubicW (esL (lastRow i)) (cubicL i) (cubicRows i)


omit [CharP K 31] in
theorem read_cross0 (w : Fin 11 → K) : read (vec 1 1 w) [(1152921504606846976,162)]=162*w 10 := by
  change ((162:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^1*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms read_cross0


omit [CharP K 31] in
theorem read_cross1 (w : Fin 11 → K) : read (vec 1 1 w) [(12288,324),(281474976710656,162)]=324*w 2^3 + 162*w 8 := by
  change ((324:ℤ):K)*(w 0^0*(w 1^0*(w 2^3*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((162:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^1*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)=_
  push_cast
  ring
#print axioms read_cross1


omit [CharP K 31] in
theorem read_cross3 (w : Fin 11 → K) : read (vec 1 1 w) [(8192,-162),(68719476736,-162),(1152921504606851072,-324)]=(-162)*w 2^2 + (-162)*w 6 + (-324)*w 2*w 10 := by
  change ((-162:ℤ):K)*(w 0^0*(w 1^0*(w 2^2*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-162:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^1*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-324:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^1*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0))=_
  push_cast
  ring
#print axioms read_cross3


omit [CharP K 31] in
theorem read_cross5 (w : Fin 11 → K) : read (vec 1 1 w) [(18014398509481984,-81)]=(-81)*w 9 := by
  change ((-81:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^1*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms read_cross5


omit [CharP K 31] in
theorem read_cross6 (w : Fin 11 → K) : read (vec 1 1 w) [(12288,378),(68719480832,-486),(281474976710656,-108),(1152921504606855168,486),(1152921573326323712,-324)]=378*w 2^3 + (-486)*w 2*w 6 + (-108)*w 8 + 486*w 2^2*w 10 + (-324)*w 6*w 10 := by
  change ((378:ℤ):K)*(w 0^0*(w 1^0*(w 2^3*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-486:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^1*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-108:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^1*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((486:ℤ):K)*(w 0^0*(w 1^0*(w 2^2*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^1*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-324:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^1*(w 7^0*(w 8^0*(w 9^0*(w 10^1*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0))))=_
  push_cast
  ring
#print axioms read_cross6

theorem shared_zero (w : Fin 11 → K) (g : w 4=1) (x : w 5=1)
    (h : ∀ i,evalTerms (sharedRows i) w=0) :
    w 2=0 ∧ w 6=0 ∧ w 8=0 ∧ w 9=0 ∧ w 10=0 := by
  have hm : Fix.valid ⟨[],[4,5]⟩ (vec 1 1 w) := by
    constructor
    · simp
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | rfl | bad
    · exact g
    · exact x
    · simp at bad
  have e0 := read_special _ w _ hm (h 0) (q:=[(1152921504606846976,162)])
    (by decide +kernel) (by decide +kernel)
  rw [read_cross0] at e0
  have e1 := read_special _ w _ hm (h 1) (q:=[(12288,324),(281474976710656,162)])
    (by decide +kernel) (by decide +kernel)
  rw [read_cross1] at e1
  have e3 := read_special _ w _ hm (h 3) (q:=[(8192,-162),(68719476736,-162),(1152921504606851072,-324)])
    (by decide +kernel) (by decide +kernel)
  rw [read_cross3] at e3
  have e5 := read_special _ w _ hm (h 5) (q:=[(18014398509481984,-81)])
    (by decide +kernel) (by decide +kernel)
  rw [read_cross5] at e5
  have e6 := read_special _ w _ hm (h 6) (q:=[(12288,378),(68719480832,-486),(281474976710656,-108),(1152921504606855168,486),(1152921573326323712,-324)])
    (by decide +kernel) (by decide +kernel)
  rw [read_cross6] at e6
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  have r : w 10=0 := by linear_combination 9*e0-47*w 10*hp
  simp only [r,mul_zero,add_zero] at e3 e6
  have c : w 8+2*w 2^3=0 := by linear_combination 9*e1-47*(w 8+2*w 2^3)*hp
  have t : w 2^2+w 6=0 := by linear_combination -9*e3-47*(w 2^2+w 6)*hp
  have d3 : w 2^3=0 := by linear_combination 6*e6+2916*w 2*t+648*c-209*w 2^3*hp
  have d : w 2=0 := by
    by_contra ne
    exact pow_ne_zero 3 ne d3
  have s : w 9=0 := by linear_combination -18*e5-47*w 9*hp
  exact ⟨d,by simpa [d] using t,by simpa [d] using c,s,r⟩

#print axioms shared_zero
end
end MultiplicationBudget.BReflection.Balanced.Blowup
