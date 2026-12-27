import SecondPoleLinkPeakExtraPolynomial

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable [chK : CharZero K]
include chK
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {F C : Γ} {x : Upper.Raw K} {Y T V W P L : ℕ→K}

variable {Q O : ℕ→K}

omit chK in
theorem Relation.q2 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 2 (Q 18) (0) := by
  have yy : Trace v F C 2 (Y 30) (0) := h.y 30 (by decide)
  have w0 := (yy).sub (h.t2)
  apply (w0).transport
  · linear_combination -l.eq2
  ring

#print axioms Relation.q2

theorem Relation.q3 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 3 (Q 17) (5/8*x.y 29) := by
  have yy : Trace v F C 3 (Y 29) (x.y 29) := h.y 29 (by decide)
  have w0 := (yy).sub (h.t3)
  apply (w0).transport
  · linear_combination -l.eq3
  ring

#print axioms Relation.q3

omit chK in
theorem Relation.q4 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 4 (Q 16) (- x.d) := by
  have yy : Trace v F C 4 (Y 28) (0) := h.y 28 (by decide)
  have a0 := (l.q2 h).mul (h.t2) (by decide)
  have w1 := (yy).sub (a0)
  have w2 := (w1).sub (h.t4)
  apply (w2).transport
  · linear_combination -l.eq4
  ring

#print axioms Relation.q4

theorem Relation.q5 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 5 (Q 15) (0) := by
  have yy : Trace v F C 5 (Y 27) (0) := h.y 27 (by decide)
  have a0 := (l.q2 h).mul (h.t3) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q3 h).mul (h.t2) (by decide)
  have w3 := (w1).sub (a2)
  have w4 := (w3).sub (h.t5)
  apply (w4).transport
  · linear_combination -l.eq5
  ring

#print axioms Relation.q5

theorem Relation.q6 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 6 (Q 14) (- 1/3*x.f) := by
  have yy : Trace v F C 6 (Y 26) (0) := h.y 26 (by decide)
  have a0 := (l.q2 h).mul (h.t4) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q4 h).mul (h.t2) (by decide)
  have w3 := (w1).sub (a2)
  have w4 := (w3).sub (h.t6)
  apply (w4).transport
  · linear_combination -l.eq6
  ring

#print axioms Relation.q6

theorem Relation.q7 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 7 (Q 13) (- 1/2*x.y 29*x.d) := by
  have yy : Trace v F C 7 (Y 25) (0) := h.y 25 (by decide)
  have a0 := (l.q2 h).mul (h.t5) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q3 h).mul (h.t4) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q4 h).mul (h.t3) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q5 h).mul (h.t2) (by decide)
  have w7 := (w5).sub (a6)
  have w8 := (w7).sub (h.t7)
  apply (w8).transport
  · linear_combination -l.eq7
  ring

#print axioms Relation.q7

theorem Relation.q8 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 8 (Q 12) (x.d^2) := by
  have yy : Trace v F C 8 (Y 24) (0) := h.y 24 (by decide)
  have a0 := (l.q2 h).mul (h.t6) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q4 h).mul (h.t4) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q6 h).mul (h.t2) (by decide)
  have w5 := (w3).sub (a4)
  apply (w5).transport
  · linear_combination -l.eq8
  ring

#print axioms Relation.q8

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable [chK : CharZero K]
include chK
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {F C : Γ} {x : Upper.Raw K} {Y T V W P L : ℕ→K}

variable {Q O : ℕ→K}

theorem Relation.q9 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 9 (Q 11) (- 1/8*x.y 29*x.f) := by
  have yy : Trace v F C 9 (Y 23) (0) := h.y 23 (by decide)
  have a0 := (l.q2 h).mul (h.t7) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q3 h).mul (h.t6) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q4 h).mul (h.t5) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q5 h).mul (h.t4) (by decide)
  have w7 := (w5).sub (a6)
  have a8 := (l.q6 h).mul (h.t3) (by decide)
  have w9 := (w7).sub (a8)
  have a10 := (l.q7 h).mul (h.t2) (by decide)
  have w11 := (w9).sub (a10)
  have w12 := (w11).sub (h.t9)
  apply (w12).transport
  · linear_combination -l.eq9
  ring

#print axioms Relation.q9

theorem Relation.q10 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 10 (Q 10) (- 1/3*x.d*x.f) := by
  have yy : Trace v F C 10 (Y 22) (0) := h.y 22 (by decide)
  have a0 := (l.q4 h).mul (h.t6) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q6 h).mul (h.t4) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q8 h).mul (h.t2) (by decide)
  have w5 := (w3).sub (a4)
  have w6 := (w5).sub (h.t10)
  apply (w6).transport
  · linear_combination -l.eq10
  ring

#print axioms Relation.q10

theorem Relation.q11 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 11 (Q 9) (3/8*x.y 29*x.d^2) := by
  have yy : Trace v F C 11 (Y 21) (0) := h.y 21 (by decide)
  have a0 := (l.q2 h).mul (h.t9) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q4 h).mul (h.t7) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q5 h).mul (h.t6) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q6 h).mul (h.t5) (by decide)
  have w7 := (w5).sub (a6)
  have a8 := (l.q7 h).mul (h.t4) (by decide)
  have w9 := (w7).sub (a8)
  have a10 := (l.q8 h).mul (h.t3) (by decide)
  have w11 := (w9).sub (a10)
  have a12 := (l.q9 h).mul (h.t2) (by decide)
  have w13 := (w11).sub (a12)
  have w14 := (w13).sub (h.t11)
  apply (w14).transport
  · linear_combination -l.eq11
  ring

#print axioms Relation.q11

theorem Relation.q12 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 12 (Q 8) (- x.d^3+1/9*x.f^2) := by
  have yy : Trace v F C 12 (Y 20) (0) := h.y 20 (by decide)
  have a0 := (l.q10 h).mul (h.t2) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q2 h).mul (h.t10) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q6 h).mul (h.t6) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q8 h).mul (h.t4) (by decide)
  have w7 := (w5).sub (a6)
  apply (w7).transport
  · linear_combination -l.eq12
  ring

#print axioms Relation.q12

theorem Relation.q13 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 13 (Q 7) (- 1/12*x.y 29*x.d*x.f) := by
  have yy : Trace v F C 13 (Y 19) (0) := h.y 19 (by decide)
  have a0 := (l.q10 h).mul (h.t3) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q11 h).mul (h.t2) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q2 h).mul (h.t11) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q3 h).mul (h.t10) (by decide)
  have w7 := (w5).sub (a6)
  have a8 := (l.q4 h).mul (h.t9) (by decide)
  have w9 := (w7).sub (a8)
  have a10 := (l.q6 h).mul (h.t7) (by decide)
  have w11 := (w9).sub (a10)
  have a12 := (l.q7 h).mul (h.t6) (by decide)
  have w13 := (w11).sub (a12)
  have a14 := (l.q8 h).mul (h.t5) (by decide)
  have w15 := (w13).sub (a14)
  have a16 := (l.q9 h).mul (h.t4) (by decide)
  have w17 := (w15).sub (a16)
  apply (w17).transport
  · linear_combination -l.eq13
  ring

#print axioms Relation.q13

theorem Relation.q14 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 14 (Q 6) (x.d^2*x.f) := by
  have yy : Trace v F C 14 (Y 18) (0) := h.y 18 (by decide)
  have a0 := (l.q10 h).mul (h.t4) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q12 h).mul (h.t2) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q4 h).mul (h.t10) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q8 h).mul (h.t6) (by decide)
  have w7 := (w5).sub (a6)
  apply (w7).transport
  · linear_combination -l.eq14
  ring

#print axioms Relation.q14

theorem Relation.q15 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 15 (Q 5) (- 1/4*x.y 29*x.d^3+1/72*x.y 29*x.f^2) := by
  have yy : Trace v F C 15 (Y 17) (0) := h.y 17 (by decide)
  have a0 := (l.q10 h).mul (h.t5) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q11 h).mul (h.t4) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q12 h).mul (h.t3) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q13 h).mul (h.t2) (by decide)
  have w7 := (w5).sub (a6)
  have a8 := (l.q4 h).mul (h.t11) (by decide)
  have w9 := (w7).sub (a8)
  have a10 := (l.q5 h).mul (h.t10) (by decide)
  have w11 := (w9).sub (a10)
  have a12 := (l.q6 h).mul (h.t9) (by decide)
  have w13 := (w11).sub (a12)
  have a14 := (l.q8 h).mul (h.t7) (by decide)
  have w15 := (w13).sub (a14)
  have a16 := (l.q9 h).mul (h.t6) (by decide)
  have w17 := (w15).sub (a16)
  apply (w17).transport
  · linear_combination -l.eq15
  ring

#print axioms Relation.q15

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
