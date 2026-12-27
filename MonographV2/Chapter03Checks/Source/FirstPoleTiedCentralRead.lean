import FirstPoleTiedCentralRows

/-! Short integer factors in the triangular rows and in the three displacement equations. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 25000000

open Sparse

variable {K : Type} [CommRing K]

theorem eval_unit (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(0,1)]=1 := by
  change ((1:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_unit


theorem eval_neg (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(0,-1)]=(-1) := by
  change ((-1:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_neg


theorem eval_twice (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(0,2)]=2 := by
  change ((2:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_twice


theorem eval_du (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(68719476736,2),(4398046511104,-1)]=2*w 6 + (-1)*w 7 := by
  change ((2:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^1*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-1:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^1*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)=_
  push_cast
  ring
#print axioms eval_du


theorem eval_dx (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(1073741824,-1)]=(-1)*w 5 := by
  change ((-1:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^1*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_dx


theorem eval_ds (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(18014398509481984,-1)]=(-1)*w 9 := by
  change ((-1:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^1*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_ds


theorem eval_dr (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(1152921504606846976,-1)]=(-1)*w 10 := by
  change ((-1:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^1*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_dr


theorem eval_second (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(4722366482869645213697,2)]=2*w 0*S := by
  change ((2:ℤ):K)*(w 0^1*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^1*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_second


theorem eval_dub (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(1,2)]=2*w 0 := by
  change ((2:ℤ):K)*(w 0^1*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_dub


theorem eval_adjust (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(4096,2),(4722366482869645213697,-3)]=2*w 2 + (-3)*w 0*S := by
  change ((2:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-3:ℤ):K)*(w 0^1*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^1*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)=_
  push_cast
  ring
#print axioms eval_adjust


theorem eval_J4 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(1073741825,-3240)]=(-3240)*w 0*w 5 := by
  change ((-3240:ℤ):K)*(w 0^1*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^1*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_J4


theorem eval_J5 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(18014398509481984,162)]=162*w 9 := by
  change ((162:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^1*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_J5


theorem eval_J6 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(1152921504606846976,162)]=162*w 10 := by
  change ((162:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^1*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_J6


theorem eval_M8 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(262144,81)]=81*w 3 := by
  change ((81:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^1*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_M8


theorem eval_M9 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(16777216,81)]=81*w 4 := by
  change ((81:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_M9


theorem eval_M10 (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(4097,-9720),(262144,243),(16777217,243),(73786976294838206464,-1620),(4722366482869645213699,8100)]=(-9720)*w 0*w 2 + 243*w 3 + 243*w 0*w 4 + (-1620)*R + 8100*w 0^3*S := by
  change ((-9720:ℤ):K)*(w 0^1*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((243:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^1*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((243:ℤ):K)*(w 0^1*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-1620:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^1*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((8100:ℤ):K)*(w 0^3*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^1*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0))))=_
  push_cast
  ring
#print axioms eval_M10


theorem eval_kVal (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(4097,6),(1073741825,1),(73786976294838206464,1),(4722366482869645213698,-6),(4722366482869645213699,1)]=6*w 0*w 2 + 1*w 0*w 5 + 1*R + (-6)*w 0^2*S + 1*w 0^3*S := by
  change ((6:ℤ):K)*(w 0^1*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((1:ℤ):K)*(w 0^1*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^1*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((1:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^1*(S^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-6:ℤ):K)*(w 0^2*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^1*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((1:ℤ):K)*(w 0^3*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^1*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0))))=_
  push_cast
  ring
#print axioms eval_kVal
end
end MultiplicationBudget.BReflection.Balanced.Compensated
