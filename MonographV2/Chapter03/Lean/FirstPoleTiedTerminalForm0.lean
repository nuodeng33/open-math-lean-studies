import FirstPoleTiedTerminalLevels
import FirstPoleTiedEndExpand
import FirstPoleTiedAxisTerms

/-! Read the integral leading coefficients and divide out the common factor 81 in characteristic 31. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 29000000

open Sparse
variable {K : Type} [Field K] [CharP K 31]

omit [CharP K 31] in
theorem read_limitForm0 (w : Fin 11 → K) : read (vec 1 1 w) [(2,972),(65,14580),(4097,16200),(4160,-3240),(8192,-9720)]=972*w 0^2 + 14580*w 0*w 1 + 16200*w 0*w 2 + (-3240)*w 1*w 2 + (-9720)*w 2^2 := by
  change ((972:ℤ):K)*(w 0^2*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((14580:ℤ):K)*(w 0^1*(w 1^1*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((16200:ℤ):K)*(w 0^1*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-3240:ℤ):K)*(w 0^0*(w 1^1*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-9720:ℤ):K)*(w 0^0*(w 1^0*(w 2^2*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0))))=_
  push_cast
  ring
#print axioms read_limitForm0

theorem form0 (w : Fin 11 → K) (a : evalTerms (endInitial 0) w=0) :
    12*w 0^2 + 25*w 0*w 1 + 14*w 0*w 2 + 22*w 1*w 2 + 4*w 2^2=0 := by
  have key : collected (endInitial 0)=[(2,972),(65,14580),(4097,16200),(4160,-3240),(8192,-9720)] := by decide +kernel
  have e := compact_value w _ (small_of_digits
    (show (endInitial 0).all digitsOK=true by decide +kernel))
  have h : alignedKey=pair := by funext t; rfl
  rw [collected,h] at key
  change table (endInitial 0)=_ at key
  rw [key,a,read_limitForm0] at e
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  linear_combination 18*e - (564*w 0^2 + 8465*w 0*w 1 + 9406*w 0*w 2 + (-1882)*w 1*w 2 + (-5644)*w 2^2)*hp

#print axioms form0

omit [CharP K 31] in
theorem read_limitForm1 (w : Fin 11 → K) : read (vec 1 1 w) [(2,-972),(65,-14580),(4097,-16200),(4160,3240),(8192,9720),(1073741824,-3240)]=(-972)*w 0^2 + (-14580)*w 0*w 1 + (-16200)*w 0*w 2 + 3240*w 1*w 2 + 9720*w 2^2 + (-3240)*w 5 := by
  change ((-972:ℤ):K)*(w 0^2*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-14580:ℤ):K)*(w 0^1*(w 1^1*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-16200:ℤ):K)*(w 0^1*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((3240:ℤ):K)*(w 0^0*(w 1^1*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((9720:ℤ):K)*(w 0^0*(w 1^0*(w 2^2*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-3240:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^1*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)))))=_
  push_cast
  ring
#print axioms read_limitForm1

theorem form1 (w : Fin 11 → K) (a : evalTerms (endInitial 1) w=0) :
    19*w 0^2 + 6*w 0*w 1 + 17*w 0*w 2 + 9*w 1*w 2 + 27*w 2^2 + 22*w 5=0 := by
  have key : collected (endInitial 1)=[(2,-972),(65,-14580),(4097,-16200),(4160,3240),(8192,9720),(1073741824,-3240)] := by decide +kernel
  have e := compact_value w _ (small_of_digits
    (show (endInitial 1).all digitsOK=true by decide +kernel))
  have h : alignedKey=pair := by funext t; rfl
  rw [collected,h] at key
  change table (endInitial 1)=_ at key
  rw [key,a,read_limitForm1] at e
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  linear_combination 18*e - ((-565)*w 0^2 + (-8466)*w 0*w 1 + (-9407)*w 0*w 2 + 1881*w 1*w 2 + 5643*w 2^2 + (-1882)*w 5)*hp

#print axioms form1

omit [CharP K 31] in
theorem read_limitForm4 (w : Fin 11 → K) : read (vec 1 1 w) [(1,-8100),(64,1620),(4096,9720)]=(-8100)*w 0 + 1620*w 1 + 9720*w 2 := by
  change ((-8100:ℤ):K)*(w 0^1*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((1620:ℤ):K)*(w 0^0*(w 1^1*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((9720:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0))=_
  push_cast
  ring
#print axioms read_limitForm4

theorem form4 (w : Fin 11 → K) (a : evalTerms (endInitial 4) w=0) :
    24*w 0 + 20*w 1 + 27*w 2=0 := by
  have key : collected (endInitial 4)=[(1,-8100),(64,1620),(4096,9720)] := by decide +kernel
  have e := compact_value w _ (small_of_digits
    (show (endInitial 4).all digitsOK=true by decide +kernel))
  have h : alignedKey=pair := by funext t; rfl
  rw [collected,h] at key
  change table (endInitial 4)=_ at key
  rw [key,a,read_limitForm4] at e
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  linear_combination 18*e - ((-4704)*w 0 + 940*w 1 + 5643*w 2)*hp

#print axioms form4
end
end MultiplicationBudget.BReflection.Balanced.Blowup
