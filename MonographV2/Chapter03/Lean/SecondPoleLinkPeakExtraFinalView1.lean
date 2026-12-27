import SecondPoleLinkPeakExtraRemainders
import SecondPoleLinkPeakExtraCoefficients2

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 23000
open Front
variable {K : Type} [Field K]

structure Tail (T V P Q : ℕ→K) : Prop where
  q18 : Q 2=P 2+T 2*V 0
  q19 : Q 1=P 1+T 1*V 0

#print axioms Tail


def termO6 (V O : ℕ→K) :=
  - (O 8)*V 6+(O 6)

#print axioms termO6

def termT6 (T V W P : ℕ→K) :=
  - P 8*T 8*V 6+P 8*T 6+P 8*V 6*W 0+P 6*V 6*W 2- P 6*W 0+P 4*V 6- P 4*W 2- P 2

#print axioms termT6

def termD6 (V W L : ℕ→K) :=
  - L 2+L 6*V 6*W 2- L 6*W 0+L 4*V 6- L 4*W 2

#print axioms termD6

def termC6 (V P : ℕ→K) :=
  P 8*V 6- P 6

#print axioms termC6

def termU6 (V P : ℕ→K) :=
  P 6*V 6- P 4

#print axioms termU6

def termS6 (V L : ℕ→K) :=
  2*L 6*V 6- 2*L 4

#print axioms termS6

def termM6 (V : ℕ→K) :=
  - V 6^2+V 4

#print axioms termM6

def termB6 (V W : ℕ→K) :=
  V 6- 2*W 2

#print axioms termB6

def termL6 (L : ℕ→K) :=
  L 6

#print axioms termL6

def termG6 (V W L : ℕ→K) :=
  - L 6+V 6^2*W 2- V 4*W 2

#print axioms termG6

def termO5 (V O : ℕ→K) :=
  - (O 8)*V 5+(O 5)

#print axioms termO5

def termT5 (T V W P : ℕ→K) :=
  - P 8*T 8*V 5+P 8*T 5+P 8*V 5*W 0+P 6*V 5*W 2- P 5*W 0+P 4*V 5- P 4*W 1- P 3*W 2- P 1+P 11*T 2

#print axioms termT5

def termD5 (V W P L : ℕ→K) :=
  - L 1+L 6*V 5*W 2- L 5*W 0+L 4*V 5- L 4*W 1- L 3*W 2+P 11*W 2

#print axioms termD5

def termC5 (V P : ℕ→K) :=
  P 8*V 5- P 5

#print axioms termC5

def termU5 (V P : ℕ→K) :=
  P 6*V 5- P 3

#print axioms termU5

def termV5 (P : ℕ→K) :=
  - P 4

#print axioms termV5

def termS5 (V P L : ℕ→K) :=
  2*L 6*V 5- 2*L 3+2*P 11

#print axioms termS5

def termR5 (L : ℕ→K) :=
  - 2*L 4

#print axioms termR5

def termM5 (V : ℕ→K) :=
  - V 6*V 5+V 3

#print axioms termM5

def termN5 (V : ℕ→K) :=
  V 4

#print axioms termN5

def termZ5 (V : ℕ→K) :=
  V 2

#print axioms termZ5

def termB5 (V W : ℕ→K) :=
  V 5- 2*W 1

#print axioms termB5

def termL5 (L : ℕ→K) :=
  L 5

#print axioms termL5

def termG5 (V W L : ℕ→K) :=
  - L 5+V 6*V 5*W 2- V 4*W 1- V 3*W 2

#print axioms termG5

def termO3 (V W O : ℕ→K) :=
  3/4*(O 8)*V 6*V 5+1/4*(O 8)*V 6*W 1+1/4*(O 8)*V 5*W 2- (O 8)*V 3- 3/8*(O 6)*V 5- 1/4*(O 6)*W 1
      - 3/8*(O 5)*V 6- 1/4*(O 5)*W 2+(O 3)

#print axioms termO3

def termT3 (T V W P : ℕ→K) :=
  3/4*P 8*T 8*V 6*V 5+1/4*P 8*T 8*V 6*W 1+1/4*P 8*T 8*V 5*W 2- P 8*T 8*V 3- 3/8*P 8*T 6*V 5
      - 1/4*P 8*T 6*W 1- 3/8*P 8*T 5*V 6- 1/4*P 8*T 5*W 2+P 8*T 3- 3/4*P 8*V 6*V 5*W 0
      - 1/4*P 8*V 6*W 1*W 0- 1/4*P 8*V 5*W 2*W 0+P 8*V 3*W 0- 3/4*P 6*V 6*V 5*W 2- 1/4*P 6*V 6*W 2*W 1
      - 1/4*P 6*V 5*W 2^2+3/8*P 6*V 5*W 0+P 6*V 3*W 2+1/4*P 6*W 1*W 0+3/8*P 5*V 6*W 0+1/4*P 5*W 2*W 0
      - 3/4*P 4*V 6*V 5+1/8*P 4*V 6*W 1+1/8*P 4*V 5*W 2+P 4*V 3+1/2*P 4*W 2*W 1+3/8*P 3*V 6*W 2
      +1/4*P 3*W 2^2- P 3*W 0+3/8*P 2*V 5- 3/4*P 2*W 1+3/8*P 1*V 6- 3/4*P 1*W 2- 3/8*P 11*T 2*V 6
      - 1/4*P 11*T 2*W 2

#print axioms termT3

def termD3 (V W P L : ℕ→K) :=
  3/8*L 2*V 5- 3/4*L 2*W 1+3/8*L 1*V 6- 3/4*L 1*W 2- 3/4*L 6*V 6*V 5*W 2- 1/4*L 6*V 6*W 2*W 1
      - 1/4*L 6*V 5*W 2^2+3/8*L 6*V 5*W 0+L 6*V 3*W 2+1/4*L 6*W 1*W 0+3/8*L 5*V 6*W 0+1/4*L 5*W 2*W 0
      - 3/4*L 4*V 6*V 5+1/8*L 4*V 6*W 1+1/8*L 4*V 5*W 2+L 4*V 3+1/2*L 4*W 2*W 1+3/8*L 3*V 6*W 2
      +1/4*L 3*W 2^2- L 3*W 0- 3/8*P 11*V 6*W 2- 1/4*P 11*W 2^2+P 11*W 0

#print axioms termD3

def termC3 (V W P : ℕ→K) :=
  - 3/4*P 8*V 6*V 5- 1/4*P 8*V 6*W 1- 1/4*P 8*V 5*W 2+P 8*V 3+3/8*P 6*V 5+1/4*P 6*W 1+3/8*P 5*V 6
      +1/4*P 5*W 2- P 3

#print axioms termC3

def termU3 (T V W P : ℕ→K) :=
  - 3/4*P 6*V 6*V 5- 1/4*P 6*V 6*W 1- 1/4*P 6*V 5*W 2+P 6*V 3+3/8*P 4*V 5+1/4*P 4*W 1+3/8*P 3*V 6
      +1/4*P 3*W 2- P 1+P 11*T 2

#print axioms termU3

def termV3 (V W P : ℕ→K) :=
  3/8*P 4*V 6+1/4*P 4*W 2- P 2

#print axioms termV3

def termS3 (V W P L : ℕ→K) :=
  - 2*L 1- 3/2*L 6*V 6*V 5- 1/2*L 6*V 6*W 1- 1/2*L 6*V 5*W 2+2*L 6*V 3+3/4*L 4*V 5+1/2*L 4*W 1
      +3/4*L 3*V 6+1/2*L 3*W 2- 3/4*P 11*V 6+1/2*P 11*W 2

#print axioms termS3

def termR3 (V W L : ℕ→K) :=
  - 2*L 2+3/4*L 4*V 6+1/2*L 4*W 2

#print axioms termR3

def termM3 (V W : ℕ→K) :=
  3/4*V 6^2*V 5+1/4*V 6^2*W 1+1/4*V 6*V 5*W 2- 11/8*V 6*V 3- 3/8*V 5*V 4- 1/4*V 4*W 1- 1/4*V 3*W 2+V 1

#print axioms termM3

def termN3 (V W : ℕ→K) :=
  - 3/8*V 6*V 4- 1/4*V 4*W 2+V 2

#print axioms termN3

def termZ3 (V W : ℕ→K) :=
  - 3/8*V 6*V 2- 1/4*V 2*W 2+V 0

#print axioms termZ3

def termB3 (V W : ℕ→K) :=
  - 3/4*V 6*V 5+1/2*V 6*W 1+1/2*V 5*W 2+V 3- W 2*W 1

#print axioms termB3

def termL3 (V W L : ℕ→K) :=
  - 3/8*L 6*V 5- 1/4*L 6*W 1- 3/8*L 5*V 6- 1/4*L 5*W 2+L 3

#print axioms termL3

def termG3 (V W P L : ℕ→K) :=
  3/8*L 6*V 5+1/4*L 6*W 1+3/8*L 5*V 6+1/4*L 5*W 2- L 3+P 11- 3/4*V 6^2*V 5*W 2- 1/4*V 6^2*W 2*W 1
      - 1/4*V 6*V 5*W 2^2+3/8*V 6*V 4*W 1+11/8*V 6*V 3*W 2+3/8*V 5*V 4*W 2+1/2*V 4*W 2*W 1
      +1/4*V 3*W 2^2- V 2*W 1- V 1*W 2

#print axioms termG3


variable [chK : CharZero K]
include chK
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {F C : Γ} {x : Upper.Raw K} {Y T V W P L : ℕ→K}

variable {Q O : ℕ→K}
theorem Tail.p18 (k : Tail T V P Q) (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 18 (P 2) (- 14/3*x.d^3*x.f- 1/27*x.f^3) := by
  have s0 := (l.q18 h).sub (h.t10.mul h.v8 (by decide))
  apply s0.transport
  · linear_combination -k.q18
  ring

#print axioms Tail.p18
theorem Tail.p19 (k : Tail T V P Q) (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 19 (P 1) (1/8*x.y 29*x.d^4) := by
  have s0 := (l.q19 h).sub (h.t11.mul h.v8 (by decide))
  apply s0.transport
  · linear_combination -k.q19
  ring

#print axioms Tail.p19

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 23000
open Front
variable {K : Type} [Field K]

variable [chK : CharZero K]
include chK
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {F C : Γ} {x : Upper.Raw K} {Y T V W P L : ℕ→K}

variable {Q O : ℕ→K}
theorem viewO6 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    v (termO6 V O)^3≤width F C 26 := by
  have u0 := (((l.o24 h)).mul (h.v2) (by decide)).neg
  have u1 := u0.add ((l.o26 h))
  have b := u1.bound
  convert b using 3
  unfold termO6
  ring

#print axioms viewO6

theorem viewT6 (k : Tail T V P Q) (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 18 (termT6 T V W P) (- 8/3*x.d^3*x.f+4/27*x.f^3) := by
  have u0 := ((((h.p12)).mul (h.t4) (by decide)).mul (h.v2) (by decide)).neg
  have u1 := u0.add (((h.p12)).mul (h.t6) (by decide))
  have u2 := u1.add ((((h.p12)).mul (h.v2) (by decide)).mul (h.w4) (by decide))
  have u3 := u2.add ((((h.p14)).mul (h.v2) (by decide)).mul (h.w2) (by decide))
  have u4 := u3.sub (((h.p14)).mul (h.w4) (by decide))
  have u5 := u4.add (((h.p16)).mul (h.v2) (by decide))
  have u6 := u5.sub (((h.p16)).mul (h.w2) (by decide))
  have u7 := u6.sub ((k.p18 l h))
  apply u7.transport
  · unfold termT6
    ring
  ring

#print axioms viewT6

theorem viewD6 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 10 (termD6 V W L) (- 6*x.d*x.f) := by
  have u0 := ((h.l10)).neg
  have u1 := u0.add ((((h.l6)).mul (h.v2) (by decide)).mul (h.w2) (by decide))
  have u2 := u1.sub (((h.l6)).mul (h.w4) (by decide))
  have u3 := u2.add (((h.l8)).mul (h.v2) (by decide))
  have u4 := u3.sub (((h.l8)).mul (h.w2) (by decide))
  apply u4.transport
  · unfold termD6
    ring
  ring

#print axioms viewD6

theorem viewC6 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 14 (termC6 V P) (- 2*x.d^2*x.f) := by
  have u0 := ((h.p12)).mul (h.v2) (by decide)
  have u1 := u0.sub ((h.p14))
  apply u1.transport
  · unfold termC6
    ring
  ring

#print axioms viewC6

theorem viewU6 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 16 (termU6 V P) (- x.d^4- x.d*x.f^2) := by
  have u0 := ((h.p14)).mul (h.v2) (by decide)
  have u1 := u0.sub ((h.p16))
  apply u1.transport
  · unfold termU6
    ring
  ring

#print axioms viewU6

theorem viewS6 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 8 (termS6 V L) (- 6*x.d^2) := by
  have u0 := (((h.l6)).mul (h.v2) (by decide)).mul_const 2 h.two
  have u1 := u0.sub (((h.l8)).mul_const 2 h.two)
  apply u1.transport
  · unfold termS6
    ring
  ring

#print axioms viewS6

omit chK in
theorem viewM6 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 4 (termM6 V) (- 2*x.d) := by
  have u0 := (((h.v2)).mul (h.v2) (by decide)).neg
  have u1 := u0.add ((h.v4))
  apply u1.transport
  · unfold termM6
    ring
  ring

#print axioms viewM6

omit chK in
theorem viewG6 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 6 (termG6 V W L) (- x.f) := by
  have u0 := ((h.l6)).neg
  have u1 := u0.add ((((h.v2)).mul (h.v2) (by decide)).mul (h.w2) (by decide))
  have u2 := u1.sub (((h.v4)).mul (h.w2) (by decide))
  apply u2.transport
  · unfold termG6
    ring
  ring

#print axioms viewG6

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 23000
open Front
variable {K : Type} [Field K]

variable [chK : CharZero K]
include chK
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {F C : Γ} {x : Upper.Raw K} {Y T V W P L : ℕ→K}

variable {Q O : ℕ→K}
theorem viewO5 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    v (termO5 V O)^3≤width F C 27 := by
  have u0 := (((l.o24 h)).mul (h.v3) (by decide)).neg
  have u1 := u0.add ((l.o27 h))
  have b := u1.bound
  convert b using 3
  unfold termO5
  ring

#print axioms viewO5

theorem viewT5 (k : Tail T V P Q) (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 19 (termT5 T V W P) (1/4*x.y 29*x.d*x.f^2) := by
  have u0 := ((((h.p12)).mul (h.t4) (by decide)).mul (h.v3) (by decide)).neg
  have u1 := u0.add (((h.p12)).mul (h.t7) (by decide))
  have u2 := u1.add ((((h.p12)).mul (h.v3) (by decide)).mul (h.w4) (by decide))
  have u3 := u2.add ((((h.p14)).mul (h.v3) (by decide)).mul (h.w2) (by decide))
  have u4 := u3.sub (((h.p15)).mul (h.w4) (by decide))
  have u5 := u4.add (((h.p16)).mul (h.v3) (by decide))
  have u6 := u5.sub (((h.p16)).mul (h.w3) (by decide))
  have u7 := u6.sub (((h.p17)).mul (h.w2) (by decide))
  have u8 := u7.sub ((k.p19 l h))
  have u9 := u8.add (((h.p9)).mul (h.t10) (by decide))
  apply u9.transport
  · unfold termT5
    ring
  ring

#print axioms viewT5

theorem viewC5 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 15 (termC5 V P) (1/24*x.y 29*x.f^2) := by
  have u0 := ((h.p12)).mul (h.v3) (by decide)
  have u1 := u0.sub ((h.p15))
  apply u1.transport
  · unfold termC5
    ring
  ring

#print axioms viewC5

theorem viewU5 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 17 (termU5 V P) (1/4*x.y 29*x.d^2*x.f) := by
  have u0 := ((h.p14)).mul (h.v3) (by decide)
  have u1 := u0.sub ((h.p17))
  apply u1.transport
  · unfold termU5
    ring
  ring

#print axioms viewU5

theorem viewV5 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 16 (termV5 P) (- x.d^4- x.d*x.f^2) := by
  have u0 := ((h.p16)).neg
  apply u0.transport
  · unfold termV5
    ring
  ring

#print axioms viewV5

theorem viewS5 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 9 (termS5 V P L) (1/4*x.y 29*x.f) := by
  have u0 := (((h.l6)).mul (h.v3) (by decide)).mul_const 2 h.two
  have u1 := u0.sub (((h.l9)).mul_const 2 h.two)
  have u2 := u1.add (((h.p9)).mul_const 2 h.two)
  apply u2.transport
  · unfold termS5
    ring
  ring

#print axioms viewS5

theorem viewR5 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 8 (termR5 L) (- 6*x.d^2) := by
  have u0 := (((h.l8)).mul_const 2 h.two).neg
  apply u0.transport
  · unfold termR5
    ring
  ring

#print axioms viewR5

omit chK in
theorem viewN5 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 4 (termN5 V) (- 2*x.d) := by
  have u0 := (h.v4)
  apply u0.transport
  · unfold termN5
    ring
  ring

#print axioms viewN5

theorem viewZ5 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 6 (termZ5 V) (- 2/3*x.f) := by
  have u0 := (h.v6)
  apply u0.transport
  · unfold termZ5
    ring
  ring

#print axioms viewZ5

theorem viewG5 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 7 (termG5 V W L) (1/4*x.y 29*x.d) := by
  have u0 := ((h.l7)).neg
  have u1 := u0.add ((((h.v2)).mul (h.v3) (by decide)).mul (h.w2) (by decide))
  have u2 := u1.sub (((h.v4)).mul (h.w3) (by decide))
  have u3 := u2.sub (((h.v5)).mul (h.w2) (by decide))
  apply u3.transport
  · unfold termG5
    ring
  ring

#print axioms viewG5

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
