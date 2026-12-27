import FirstPoleTiedCentralActual

/-! Subtract the three quotient rows before specialization. This gives a simultaneous linear expression in the four displacements. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 25000000

open Sparse

variable {K : Type} [CommRing K]

def factors8 : List (IP × IP) :=
  [(J8,[(0,1)]),
   (I1,[(0,1)]),
   (M8,[(68719476736,2),(4398046511104,-1)]),
   (X8,[(1073741824,-1)]),
   (B8,[(18014398509481984,-1)]),
   (D8,[(1152921504606846976,-1)])]

theorem checked8 : check factors8=true := by decide +kernel

theorem split8 (z : State K) :
    z.ev J8+z.ev I1=
      z.ev M8*(z.w 7-2*z.w 6)+z.w 5*z.ev X8+z.w 9*z.ev B8+z.w 10*z.ev D8 := by
  have h := check_sound (vec z.H z.S z.w) factors8 checked8
  simp only [factors8,value,eval_unit,eval_du,eval_dx,eval_ds,eval_dr] at h
  unfold State.ev
  linear_combination h

def factors9 : List (IP × IP) :=
  [(J9,[(0,1)]),
   (I2,[(0,1)]),
   (M9,[(68719476736,2),(4398046511104,-1)]),
   (X9,[(1073741824,-1)]),
   (B9,[(18014398509481984,-1)]),
   (D9,[(1152921504606846976,-1)])]

theorem checked9 : check factors9=true := by decide +kernel

theorem split9 (z : State K) :
    z.ev J9+z.ev I2=
      z.ev M9*(z.w 7-2*z.w 6)+z.w 5*z.ev X9+z.w 9*z.ev B9+z.w 10*z.ev D9 := by
  have h := check_sound (vec z.H z.S z.w) factors9 checked9
  simp only [factors9,value,eval_unit,eval_du,eval_dx,eval_ds,eval_dr] at h
  unfold State.ev
  linear_combination h

def factors10 : List (IP × IP) :=
  [(J10,[(0,1)]),
   (I3,[(0,1)]),
   (M10,[(68719476736,2),(4398046511104,-1)]),
   (X10,[(1073741824,-1)]),
   (B10,[(18014398509481984,-1)]),
   (D10,[(1152921504606846976,-1)])]

theorem checked10 : check factors10=true := by decide +kernel

theorem split10 (z : State K) :
    z.ev J10+z.ev I3=
      z.ev M10*(z.w 7-2*z.w 6)+z.w 5*z.ev X10+z.w 9*z.ev B10+z.w 10*z.ev D10 := by
  have h := check_sound (vec z.H z.S z.w) factors10 checked10
  simp only [factors10,value,eval_unit,eval_du,eval_dx,eval_ds,eval_dr] at h
  unfold State.ev
  linear_combination h

theorem split_row (z : State K) (i : Fin 3) :
    z.ev (slope (lowRow i))+z.ev (intercept (quotRow i))=
      z.ev (colM i)*(z.w 7-2*z.w 6)+z.w 5*z.ev (colX i)+
      z.w 9*z.ev (colB i)+z.w 10*z.ev (colD i) := by
  fin_cases i
  · exact split8 z
  · exact split9 z
  · exact split10 z


theorem eval_linear (R S : K) (w : Fin 11 → K) :
    read (vec R S w) [(1073741824,1620)]=1620*w 5 := by
  change ((1620:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^1*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*(R^0*(S^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms eval_linear

def seventh : List (IP × IP) :=
  [(J7,[(0,1)]),(I0,[(0,1)]),(kVal,[(1073741824,1620)])]

theorem checked7 : check seventh=true := by decide +kernel

theorem split7 (z : State K) : z.ev J7+z.ev I0= -1620*z.w 5*z.N := by
  have h := check_sound (vec z.H z.S z.w) seventh checked7
  have x : read (vec z.H z.S z.w) [(1073741824,1620)]=1620*z.w 5 := by
    exact eval_linear z.H z.S z.w
  have k : read (vec z.H z.S z.w) kVal=z.N := by
    unfold kVal State.N State.L
    rw [eval_kVal]
    ring
  simp only [seventh,value,eval_unit,k,x] at h
  unfold State.ev
  linear_combination h

theorem split4 (z : State K) : z.ev J4= -3240*z.w 0*z.w 5 :=
  eval_J4 z.H z.S z.w
theorem split5 (z : State K) : z.ev J5=162*z.w 9 := eval_J5 z.H z.S z.w
theorem split6 (z : State K) : z.ev J6=162*z.w 10 := eval_J6 z.H z.S z.w

#print axioms checked8
#print axioms split8
#print axioms checked9
#print axioms split9
#print axioms checked10
#print axioms split10
#print axioms split_row
#print axioms checked7
#print axioms split7
#print axioms split4
#print axioms split5
#print axioms split6
end
end MultiplicationBudget.BReflection.Balanced.Compensated
