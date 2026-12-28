module

public import AQuadricParam.Variables

/-! Universal coefficient expressions in the finite rational parameter polynomial ring.
Each specialization identity is verified against the original field-valued Input. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricParam
open scoped Classical
noncomputable section
attribute [local simp] map_ofNat

def pP : Parameters :=
  sP 14 - 4*aP

@[simp] theorem specialize_pP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d pP = d.p := by
  simp [pP,AQuadric.Input.p]

def qP : Parameters :=
  sP 13 - 4*bP

@[simp] theorem specialize_qP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d qP = d.q := by
  simp [qP,AQuadric.Input.q]

def D10P : Parameters :=
  (sP 14) - aP

@[simp] theorem specialize_D10P {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d D10P = d.D10 := by
  simp [D10P,AQuadric.Input.D10]

def TP : Parameters :=
  (sP 11) - 3*(sP 13)*aP - 3*(sP 14)*bP + 12*aP*bP

@[simp] theorem specialize_TP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d TP = d.T := by
  simp [TP,AQuadric.Input.T]

def BP : Parameters :=
  -2*(sP 10)*bP + 3*(sP 11)*aP^2 + 6*(sP 12)*aP*bP - 4*(sP 13)*aP^3 +
    3*(sP 13)*bP^2 - 12*(sP 14)*aP^2*bP + (sP 7) - 2*(sP 9)*aP + 20*aP^3*bP -
    4*bP^3

@[simp] theorem specialize_BP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d BP = d.B := by
  simp [BP,AQuadric.Input.B]

def MP : Parameters :=
  -3*(sP 10)*aP^2*bP + (sP 11)*aP^4 - 3*(sP 11)*aP*bP^2 + 4*(sP 12)*aP^3*bP -
    (sP 12)*bP^3 - (sP 13)*aP^5 + 6*(sP 13)*aP^2*bP^2 - 5*(sP 14)*aP^4*bP +
    4*(sP 14)*aP*bP^3 + (sP 3) - (sP 5)*aP - (sP 6)*bP + (sP 7)*aP^2 +
    2*(sP 8)*aP*bP - (sP 9)*aP^3 + (sP 9)*bP^2 + 6*aP^5*bP - 10*aP^2*bP^3

@[simp] theorem specialize_MP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d MP = d.M := by
  simp [MP,AQuadric.Input.M]

def AP : Parameters :=
  (rP 11) - (rP 13)*(sP 14) + (rP 13)*aP - (rP 14)*(sP 13) + (rP 14)*bP -
    (rP 15)*(sP 12) + (rP 15)*(sP 14)^2 - (rP 15)*(sP 14)*aP

@[simp] theorem specialize_AP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d AP = d.A := by
  simp [AP,AQuadric.Input.A]

def middleP : Parameters :=
  kP*BP + rP 15

@[simp] theorem specialize_middleP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d middleP = d.middle := by
  simp [middleP,AQuadric.Input.middle]

def offsetP : Parameters :=
  TP*kP^3*invP 4 + kP^2*MP - kP*AP

@[simp] theorem specialize_offsetP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d offsetP = d.offset := by
  simp [offsetP,AQuadric.Input.offset,div_eq_mul_inv]

def discP : Parameters :=
  middleP^2 - 4*TP*offsetP

@[simp] theorem specialize_discP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d discP = d.disc := by
  simp [discP,AQuadric.Input.disc]

def cUUP : Parameters :=
  2*kP^2*(sP 10)*bP - 3*kP^2*(sP 11)*aP^2 - 6*kP^2*(sP 12)*aP*bP +
    4*kP^2*(sP 13)*aP^3 - 3*kP^2*(sP 13)*bP^2 + 12*kP^2*(sP 14)*aP^2*bP -
    kP^2*(sP 7) + 2*kP^2*(sP 9)*aP - 20*kP^2*aP^3*bP + 4*kP^2*bP^3 - kP*(rP 15)

@[simp] theorem specialize_cUUP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d cUUP = d.cUU := by
  simp [cUUP,AQuadric.Input.cUU]

def cUWP : Parameters :=
  -kP^3 + 2*kP^2*(sP 10)*aP + 2*kP^2*(sP 11)*bP - 2*kP^2*(sP 12)*aP^2 -
    4*kP^2*(sP 13)*aP*bP + 2*kP^2*(sP 14)*aP^3 - 2*kP^2*(sP 14)*bP^2 -
    2*kP^2*(sP 8) - 2*kP^2*aP^4 + 6*kP^2*aP*bP^2

@[simp] theorem specialize_cUWP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d cUWP = d.cUW := by
  simp [cUWP,AQuadric.Input.cUW]

def cULP : Parameters :=
  3*kP^3*(sP 13)*invP 4 - 3*kP^3*bP + 8*kP^2*(sP 10)*aP*bP - 7*kP^2*(sP 11)*aP^3 +
    3*kP^2*(sP 11)*bP^2 - 18*kP^2*(sP 12)*aP^2*bP + 9*kP^2*(sP 13)*aP^4 -
    15*kP^2*(sP 13)*aP*bP^2 + 32*kP^2*(sP 14)*aP^3*bP - 4*kP^2*(sP 14)*bP^3 +
    kP^2*(sP 5) - 3*kP^2*(sP 7)*aP - 2*kP^2*(sP 8)*bP + 5*kP^2*(sP 9)*aP^2 -
    50*kP^2*aP^4*bP + 24*kP^2*aP*bP^3 + kP*(rP 13) - kP*(rP 15)*(sP 14) -
    kP*(rP 15)*aP

@[simp] theorem specialize_cULP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d cULP = d.cUL := by
  simp [cULP,AQuadric.Input.cUL,div_eq_mul_inv]

def cWLP : Parameters :=
  3*kP^3*(sP 14)*invP 4 - 3*kP^3*aP + 3*kP^2*(sP 10)*aP^2 + 6*kP^2*(sP 11)*aP*bP -
    4*kP^2*(sP 12)*aP^3 + 3*kP^2*(sP 12)*bP^2 - 12*kP^2*(sP 13)*aP^2*bP +
    5*kP^2*(sP 14)*aP^4 - 12*kP^2*(sP 14)*aP*bP^2 + kP^2*(sP 6) -
    2*kP^2*(sP 8)*aP - 2*kP^2*(sP 9)*bP - 6*kP^2*aP^5 + 30*kP^2*aP^2*bP^2 +
    kP*(rP 14)

@[simp] theorem specialize_cWLP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d cWLP = d.cWL := by
  simp [cWLP,AQuadric.Input.cWL,div_eq_mul_inv]

def cLLP : Parameters :=
  -3*kP^3*(sP 13)*(sP 14)*invP 2 + 6*kP^3*(sP 13)*aP + 6*kP^3*(sP 14)*bP -
    24*kP^3*aP*bP - 2*kP^2*(sP 10)*(sP 11)*aP - 2*kP^2*(sP 10)*(sP 12)*bP +
    3*kP^2*(sP 10)*(sP 13)*aP^2 + 2*kP^2*(sP 10)*(sP 14)*aP*bP +
    18*kP^2*(sP 10)*aP^2*bP - 2*kP^2*(sP 11)^2*bP + 5*kP^2*(sP 11)*(sP 12)*aP^2 +
    4*kP^2*(sP 11)*(sP 13)*aP*bP - kP^2*(sP 11)*(sP 14)*aP^3 +
    5*kP^2*(sP 11)*(sP 14)*bP^2 + 2*kP^2*(sP 11)*(sP 8) - 16*kP^2*(sP 11)*aP^4 +
    12*kP^2*(sP 11)*aP*bP^2 + 6*kP^2*(sP 12)^2*aP*bP -
    6*kP^2*(sP 12)*(sP 13)*aP^3 - 12*kP^2*(sP 12)*(sP 14)*aP^2*bP +
    kP^2*(sP 12)*(sP 7) - 2*kP^2*(sP 12)*(sP 9)*aP - 28*kP^2*(sP 12)*aP^3*bP +
    10*kP^2*(sP 12)*bP^3 + 3*kP^2*(sP 13)*(sP 14)*aP*bP^2 - kP^2*(sP 13)*(sP 6) -
    4*kP^2*(sP 13)*(sP 8)*aP + 2*kP^2*(sP 13)*(sP 9)*bP + 22*kP^2*(sP 13)*aP^5 -
    72*kP^2*(sP 13)*aP^2*bP^2 - 2*kP^2*(sP 14)^2*aP^3*bP - 2*kP^2*(sP 14)^2*bP^3 -
    kP^2*(sP 14)*(sP 5) + kP^2*(sP 14)*(sP 7)*aP - 4*kP^2*(sP 14)*(sP 8)*bP -
    kP^2*(sP 14)*(sP 9)*aP^2 + 90*kP^2*(sP 14)*aP^4*bP -
    46*kP^2*(sP 14)*aP*bP^3 - 2*kP^2*(sP 3) + 6*kP^2*(sP 5)*aP +
    6*kP^2*(sP 6)*bP - 10*kP^2*(sP 7)*aP^2 + 4*kP^2*(sP 8)*aP*bP +
    14*kP^2*(sP 9)*aP^3 - 10*kP^2*(sP 9)*bP^2 - 132*kP^2*aP^5*bP +
    148*kP^2*aP^2*bP^3 - kP*(rP 13)*(sP 14) + 4*kP*(rP 13)*aP -
    kP*(rP 14)*(sP 13) + 4*kP*(rP 14)*bP + kP*(rP 15)*(sP 12) +
    kP*(rP 15)*(sP 14)^2 - 5*kP*(rP 15)*(sP 14)*aP

@[simp] theorem specialize_cLLP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d cLLP = d.cLL := by
  simp [cLLP,AQuadric.Input.cLL,div_eq_mul_inv]

def cULWP : Parameters :=
  2*kP*(sP 12) - 4*kP*(sP 14)*aP + 6*kP*aP^2

@[simp] theorem specialize_cULWP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d cULWP = d.cULW := by
  simp [cULWP,AQuadric.Input.cULW]

def cULLP : Parameters :=
  4*kP*(sP 11)*aP + 3*kP*(sP 12)*bP - 9*kP*(sP 13)*aP^2 - 15*kP*(sP 14)*aP*bP -
    kP*(sP 9) + 42*kP*aP^2*bP

@[simp] theorem specialize_cULLP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d cULLP = d.cULL := by
  simp [cULLP,AQuadric.Input.cULL]

def cWLLP : Parameters :=
  -kP*(sP 10) + 3*kP*(sP 12)*aP + 3*kP*(sP 13)*bP - 6*kP*(sP 14)*aP^2 +
    10*kP*aP^3 - 6*kP*bP^2

@[simp] theorem specialize_cWLLP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d cWLLP = d.cWLL := by
  simp [cWLLP,AQuadric.Input.cWLL]

def cLLLP : Parameters :=
  kP*(sP 10)*(sP 13) - 6*kP*(sP 10)*bP - 2*kP*(sP 11)*(sP 12) +
    12*kP*(sP 11)*aP^2 + 3*kP*(sP 12)*(sP 13)*aP + 3*kP*(sP 12)*(sP 14)*bP +
    6*kP*(sP 12)*aP*bP - 3*kP*(sP 13)^2*bP + 3*kP*(sP 13)*(sP 14)*aP^2 -
    29*kP*(sP 13)*aP^3 + 21*kP*(sP 13)*bP^2 + 3*kP*(sP 14)^2*aP*bP +
    kP*(sP 14)*(sP 9) - 69*kP*(sP 14)*aP^2*bP + kP*(sP 7) - 6*kP*(sP 9)*aP +
    144*kP*aP^3*bP - 28*kP*bP^3

@[simp] theorem specialize_cLLLP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d cLLLP = d.cLLL := by
  simp [cLLLP,AQuadric.Input.cLLL]

def rUP : Parameters :=
  kP^4*(sP 11)*aP + 3*kP^4*(sP 12)*bP*invP 4 - 9*kP^4*(sP 13)*aP^2*invP 4 -
    15*kP^4*(sP 14)*aP*bP*invP 4 - kP^4*(sP 9)*invP 4 + 21*kP^4*aP^2*bP*invP 2 - kP^3*(sP 1) -
    7*kP^3*(sP 10)*aP^3*bP + kP^3*(sP 10)*bP^3 + 2*kP^3*(sP 11)*aP^5 -
    9*kP^3*(sP 11)*aP^2*bP^2 + 9*kP^3*(sP 12)*aP^4*bP - 5*kP^3*(sP 12)*aP*bP^3 -
    2*kP^3*(sP 13)*aP^6 + 16*kP^3*(sP 13)*aP^3*bP^2 - kP^3*(sP 13)*bP^4 -
    11*kP^3*(sP 14)*aP^5*bP + 14*kP^3*(sP 14)*aP^2*bP^3 + 2*kP^3*(sP 3)*aP +
    kP^3*(sP 4)*bP - 2*kP^3*(sP 5)*aP^2 - 3*kP^3*(sP 6)*aP*bP +
    2*kP^3*(sP 7)*aP^3 - kP^3*(sP 7)*bP^2 + 5*kP^3*(sP 8)*aP^2*bP -
    2*kP^3*(sP 9)*aP^4 + 4*kP^3*(sP 9)*aP*bP^2 + 13*kP^3*aP^6*bP -
    30*kP^3*aP^3*bP^3 + kP^3*bP^5 - kP^2*(rP 11)*(sP 14) - kP^2*(rP 12)*(sP 13) +
    kP^2*(rP 12)*bP - kP^2*(rP 13)*(sP 12) + kP^2*(rP 13)*(sP 14)^2 -
    kP^2*(rP 13)*aP^2 - kP^2*(rP 14)*(sP 11) + 2*kP^2*(rP 14)*(sP 13)*(sP 14) -
    kP^2*(rP 14)*(sP 14)*bP - kP^2*(rP 14)*aP*bP - kP^2*(rP 15)*(sP 10) +
    2*kP^2*(rP 15)*(sP 12)*(sP 14) + kP^2*(rP 15)*(sP 13)^2 -
    kP^2*(rP 15)*(sP 13)*bP - kP^2*(rP 15)*(sP 14)^3 + kP^2*(rP 15)*(sP 14)*aP^2 +
    kP^2*(rP 9)

@[simp] theorem specialize_rUP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d rUP = d.rU := by
  simp [rUP,AQuadric.Input.rU,div_eq_mul_inv]

def rWP : Parameters :=
  -kP^4*(sP 10)*invP 4 + 3*kP^4*(sP 12)*aP*invP 4 + 3*kP^4*(sP 13)*bP*invP 4 -
    3*kP^4*(sP 14)*aP^2*invP 2 + 5*kP^4*aP^3*invP 2 - 3*kP^4*bP^2*invP 2 - kP^3*(sP 10)*aP^4 +
    3*kP^3*(sP 10)*aP*bP^2 - 4*kP^3*(sP 11)*aP^3*bP + kP^3*(sP 11)*bP^3 +
    kP^3*(sP 12)*aP^5 - 6*kP^3*(sP 12)*aP^2*bP^2 + 5*kP^3*(sP 13)*aP^4*bP -
    4*kP^3*(sP 13)*aP*bP^3 - kP^3*(sP 14)*aP^6 + 10*kP^3*(sP 14)*aP^3*bP^2 -
    kP^3*(sP 14)*bP^4 - kP^3*(sP 2) + kP^3*(sP 4)*aP + kP^3*(sP 5)*bP -
    kP^3*(sP 6)*aP^2 - 2*kP^3*(sP 7)*aP*bP + kP^3*(sP 8)*aP^3 -
    kP^3*(sP 8)*bP^2 + 3*kP^3*(sP 9)*aP^2*bP + kP^3*aP^7 - 15*kP^3*aP^4*bP^2 +
    5*kP^3*aP*bP^4 + kP^2*(rP 10) - kP^2*(rP 12)*(sP 14) + kP^2*(rP 12)*aP -
    kP^2*(rP 13)*(sP 13) + kP^2*(rP 13)*bP - kP^2*(rP 14)*(sP 12) +
    kP^2*(rP 14)*(sP 14)^2 - kP^2*(rP 14)*(sP 14)*aP - kP^2*(rP 15)*(sP 11) +
    2*kP^2*(rP 15)*(sP 13)*(sP 14) - kP^2*(rP 15)*(sP 13)*aP -
    kP^2*(rP 15)*(sP 14)*bP

@[simp] theorem specialize_rWP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d rWP = d.rW := by
  simp [rWP,AQuadric.Input.rW,div_eq_mul_inv]

def rLP : Parameters :=
  kP^4*(sP 10)*(sP 13)*invP 4 - kP^4*(sP 10)*bP*invP 2 - kP^4*(sP 11)*(sP 14)*aP +
    3*kP^4*(sP 11)*aP^2 - 3*kP^4*(sP 12)*(sP 13)*aP*invP 4 -
    3*kP^4*(sP 12)*(sP 14)*bP*invP 4 + 9*kP^4*(sP 12)*aP*bP*invP 2 - 3*kP^4*(sP 13)^2*bP*invP 4 +
    15*kP^4*(sP 13)*(sP 14)*aP^2*invP 4 - 39*kP^4*(sP 13)*aP^3*invP 4 +
    15*kP^4*(sP 13)*bP^2*invP 4 + 15*kP^4*(sP 14)^2*aP*bP*invP 4 + kP^4*(sP 14)*(sP 9)*invP 4 -
    111*kP^4*(sP 14)*aP^2*bP*invP 4 - kP^4*(sP 7)*invP 4 - kP^4*(sP 9)*aP*invP 2 +
    44*kP^4*aP^3*bP - 5*kP^4*bP^3 + kP^3*(sP 1)*(sP 14) - 4*kP^3*(sP 1)*aP -
    2*kP^3*(sP 10)^2*aP*bP + 3*kP^3*(sP 10)*(sP 11)*aP^3 -
    2*kP^3*(sP 10)*(sP 11)*bP^2 + 8*kP^3*(sP 10)*(sP 12)*aP^2*bP -
    3*kP^3*(sP 10)*(sP 13)*aP^4 + 4*kP^3*(sP 10)*(sP 13)*aP*bP^2 -
    7*kP^3*(sP 10)*(sP 14)*aP^3*bP + kP^3*(sP 10)*(sP 14)*bP^3 +
    kP^3*(sP 10)*(sP 7)*aP + 2*kP^3*(sP 10)*(sP 8)*bP -
    2*kP^3*(sP 10)*(sP 9)*aP^2 - 7*kP^3*(sP 10)*aP^4*bP +
    6*kP^3*(sP 10)*aP*bP^3 + 3*kP^3*(sP 11)^2*aP^2*bP -
    3*kP^3*(sP 11)*(sP 12)*aP^4 + 6*kP^3*(sP 11)*(sP 12)*aP*bP^2 -
    6*kP^3*(sP 11)*(sP 13)*aP^3*bP + 2*kP^3*(sP 11)*(sP 13)*bP^3 +
    kP^3*(sP 11)*(sP 14)*aP^5 - 6*kP^3*(sP 11)*(sP 14)*aP^2*bP^2 +
    kP^3*(sP 11)*(sP 7)*bP - 3*kP^3*(sP 11)*(sP 8)*aP^2 -
    2*kP^3*(sP 11)*(sP 9)*aP*bP + 4*kP^3*(sP 11)*aP^6 -
    20*kP^3*(sP 11)*aP^3*bP^2 - 6*kP^3*(sP 12)^2*aP^3*bP +
    3*kP^3*(sP 12)*(sP 13)*aP^5 - 9*kP^3*(sP 12)*(sP 13)*aP^2*bP^2 +
    9*kP^3*(sP 12)*(sP 14)*aP^4*bP - kP^3*(sP 12)*(sP 14)*aP*bP^3 -
    kP^3*(sP 12)*(sP 7)*aP^2 - 6*kP^3*(sP 12)*(sP 8)*aP*bP +
    2*kP^3*(sP 12)*(sP 9)*aP^3 + 10*kP^3*(sP 12)*aP^5*bP -
    21*kP^3*(sP 12)*aP^2*bP^3 + 3*kP^3*(sP 13)^2*aP^4*bP -
    2*kP^3*(sP 13)^2*aP*bP^3 - kP^3*(sP 13)*(sP 14)*aP^6 +
    5*kP^3*(sP 13)*(sP 14)*aP^3*bP^2 - kP^3*(sP 13)*(sP 14)*bP^4 +
    kP^3*(sP 13)*(sP 2) - kP^3*(sP 13)*(sP 4)*aP - kP^3*(sP 13)*(sP 5)*bP +
    kP^3*(sP 13)*(sP 6)*aP^2 + 3*kP^3*(sP 13)*(sP 8)*aP^3 -
    2*kP^3*(sP 13)*(sP 8)*bP^2 + kP^3*(sP 13)*(sP 9)*aP^2*bP -
    4*kP^3*(sP 13)*aP^7 + 38*kP^3*(sP 13)*aP^4*bP^2 - 8*kP^3*(sP 13)*aP*bP^4 -
    kP^3*(sP 14)^2*aP^5*bP - 2*kP^3*(sP 14)^2*aP^2*bP^3 -
    2*kP^3*(sP 14)*(sP 3)*aP - kP^3*(sP 14)*(sP 4)*bP +
    2*kP^3*(sP 14)*(sP 5)*aP^2 + 3*kP^3*(sP 14)*(sP 6)*aP*bP -
    kP^3*(sP 14)*(sP 7)*aP^3 + 7*kP^3*(sP 14)*(sP 8)*aP^2*bP -
    2*kP^3*(sP 14)*(sP 9)*aP*bP^2 - 24*kP^3*(sP 14)*aP^6*bP +
    62*kP^3*(sP 14)*aP^3*bP^3 - kP^3*(sP 14)*bP^5 - 4*kP^3*(sP 2)*bP +
    7*kP^3*(sP 3)*aP^2 + 8*kP^3*(sP 4)*aP*bP - 7*kP^3*(sP 5)*aP^3 +
    4*kP^3*(sP 5)*bP^2 - 15*kP^3*(sP 6)*aP^2*bP - kP^3*(sP 7)*(sP 8) +
    6*kP^3*(sP 7)*aP^4 - 9*kP^3*(sP 7)*aP*bP^2 + 2*kP^3*(sP 8)*(sP 9)*aP +
    2*kP^3*(sP 8)*aP^3*bP - 5*kP^3*(sP 9)*aP^5 + 21*kP^3*(sP 9)*aP^2*bP^2 +
    30*kP^3*aP^7*bP - 106*kP^3*aP^4*bP^3 + 12*kP^3*aP*bP^5 + 2*kP^2*(rP 10)*bP +
    kP^2*(rP 11)*(sP 12) - 2*kP^2*(rP 11)*(sP 14)*aP + kP^2*(rP 12)*(sP 11) -
    3*kP^2*(rP 12)*(sP 13)*aP - 3*kP^2*(rP 12)*(sP 14)*bP +
    6*kP^2*(rP 12)*aP*bP + kP^2*(rP 13)*(sP 10) - kP^2*(rP 13)*(sP 12)*(sP 14) -
    2*kP^2*(rP 13)*(sP 12)*aP - 3*kP^2*(rP 13)*(sP 13)*bP +
    2*kP^2*(rP 13)*(sP 14)^2*aP + kP^2*(rP 13)*(sP 14)*aP^2 -
    3*kP^2*(rP 13)*aP^3 + 3*kP^2*(rP 13)*bP^2 - kP^2*(rP 14)*(sP 11)*(sP 14) -
    2*kP^2*(rP 14)*(sP 11)*aP - kP^2*(rP 14)*(sP 12)*(sP 13) -
    2*kP^2*(rP 14)*(sP 12)*bP + 5*kP^2*(rP 14)*(sP 13)*(sP 14)*aP +
    3*kP^2*(rP 14)*(sP 14)^2*bP - 5*kP^2*(rP 14)*(sP 14)*aP*bP +
    kP^2*(rP 14)*(sP 9) - 3*kP^2*(rP 14)*aP^2*bP - kP^2*(rP 15)*(sP 10)*(sP 14) -
    kP^2*(rP 15)*(sP 10)*aP - kP^2*(rP 15)*(sP 11)*(sP 13) -
    kP^2*(rP 15)*(sP 11)*bP - kP^2*(rP 15)*(sP 12)^2 +
    kP^2*(rP 15)*(sP 12)*(sP 14)^2 + 4*kP^2*(rP 15)*(sP 12)*(sP 14)*aP -
    kP^2*(rP 15)*(sP 12)*aP^2 + 3*kP^2*(rP 15)*(sP 13)^2*aP +
    6*kP^2*(rP 15)*(sP 13)*(sP 14)*bP - 8*kP^2*(rP 15)*(sP 13)*aP*bP -
    2*kP^2*(rP 15)*(sP 14)^3*aP - kP^2*(rP 15)*(sP 14)^2*aP^2 +
    4*kP^2*(rP 15)*(sP 14)*aP^3 - 4*kP^2*(rP 15)*(sP 14)*bP^2 -
    kP^2*(rP 15)*aP^4 + 3*kP^2*(rP 15)*aP*bP^2 - kP^2*(rP 7) + 2*kP^2*(rP 9)*aP

@[simp] theorem specialize_rLP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d rLP = d.rL := by
  simp [rLP,AQuadric.Input.rL,div_eq_mul_inv]

def axisP : Parameters :=
  kP*(3*bP-sP 13)

@[simp] theorem specialize_axisP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d axisP = d.axis := by
  simp [axisP,AQuadric.Input.axis]

def mixedP : Parameters :=
  -kP*D10P

@[simp] theorem specialize_mixedP {K : Type*} [Field K] [CharZero K] (d : AQuadric.Input K) :
    specialize d mixedP = d.mixed := by
  simp [mixedP,AQuadric.Input.mixed]

end
end MultiplicationBudget.AQuadricParam
