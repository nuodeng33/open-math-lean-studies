import SecondPoleLinkPeakExtraInputs

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable [chK : CharZero K]
include chK
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {F C : Γ} {x : Upper.Raw K} {Y T V W P L : ℕ→K}

omit chK in
theorem Inputs.v2 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 2 (V 6) (0) := by
  have yy : Trace v F C 2 (Y 30) (0) := h.y 30 (by decide)
  have a0 := (h.t2).mul_const 2 h.two
  have w1 := (yy).sub (a0)
  apply (w1).transport
  · linear_combination -h.source.eq2
  ring

#print axioms Inputs.v2

omit chK in
theorem Inputs.w2 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 2 (W 2) (0) := by
  have w0 := (h.t2).sub (h.v2)
  apply (w0).transport
  · linear_combination -h.source.lo2
  ring

#print axioms Inputs.w2

theorem Inputs.v3 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 3 (V 5) (1/4*x.y 29) := by
  have yy : Trace v F C 3 (Y 29) (x.y 29) := h.y 29 (by decide)
  have a0 := (h.t3).mul_const 2 h.two
  have w1 := (yy).sub (a0)
  apply (w1).transport
  · linear_combination -h.source.eq3
  ring

#print axioms Inputs.v3

theorem Inputs.w3 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 3 (W 1) (1/8*x.y 29) := by
  have w0 := (h.t3).sub (h.v3)
  apply (w0).transport
  · linear_combination -h.source.lo3
  ring

#print axioms Inputs.w3

omit chK in
theorem Inputs.v4 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 4 (V 4) (- 2*x.d) := by
  have yy : Trace v F C 4 (Y 28) (0) := h.y 28 (by decide)
  have a0 := (h.t2).mul (h.t2) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := ((h.t2).mul (h.v2) (by decide)).mul_const 2 h.two
  have w3 := (w1).sub (a2)
  have a4 := (h.t4).mul_const 2 h.two
  have w5 := (w3).sub (a4)
  apply (w5).transport
  · linear_combination -h.source.eq4
  ring

#print axioms Inputs.v4

omit chK in
theorem Inputs.w4 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 4 (W 0) (3*x.d) := by
  have a0 := (h.v2).mul (h.w2) (by decide)
  have w1 := (h.t4).sub (a0)
  have w2 := (w1).sub (h.v4)
  apply (w2).transport
  · linear_combination -h.source.lo4
  ring

#print axioms Inputs.w4

theorem Inputs.v5 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 5 (V 3) (0) := by
  have yy : Trace v F C 5 (Y 27) (0) := h.y 27 (by decide)
  have a0 := ((h.t2).mul (h.t3) (by decide)).mul_const 2 h.two
  have w1 := (yy).sub (a0)
  have a2 := ((h.t2).mul (h.v3) (by decide)).mul_const 2 h.two
  have w3 := (w1).sub (a2)
  have a4 := ((h.t3).mul (h.v2) (by decide)).mul_const 2 h.two
  have w5 := (w3).sub (a4)
  have a6 := ((h.v2).mul (h.w3) (by decide)).mul_const 2 h.two
  have w7 := (w5).sub (a6)
  have a8 := ((h.v3).mul (h.w2) (by decide)).mul_const 2 h.two
  have w9 := (w7).sub (a8)
  apply ((w9).div_const 3 h.three).transport
  · linear_combination -h.source.eq5/3-2*h.source.lo5/3
  ring

#print axioms Inputs.v5

theorem Inputs.t5 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 5 (T 7) (0) := by
  have yy : Trace v F C 5 (Y 27) (0) := h.y 27 (by decide)
  have a0 := (h.v2).mul (h.w3) (by decide)
  have w1 := (yy).add (a0)
  have a2 := (h.v3).mul (h.w2) (by decide)
  have w3 := (w1).add (a2)
  have a4 := ((h.t2).mul (h.t3) (by decide)).mul_const 2 h.two
  have w5 := (w3).sub (a4)
  have a6 := ((h.t2).mul (h.v3) (by decide)).mul_const 2 h.two
  have w7 := (w5).sub (a6)
  have a8 := ((h.t3).mul (h.v2) (by decide)).mul_const 2 h.two
  have w9 := (w7).sub (a8)
  apply ((w9).div_const 3 h.three).transport
  · linear_combination -h.source.eq5/3+h.source.lo5/3
  ring

#print axioms Inputs.t5

theorem Inputs.v6 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 6 (V 2) (- 2/3*x.f) := by
  have yy : Trace v F C 6 (Y 26) (0) := h.y 26 (by decide)
  have a0 := (h.l6).mul_const 2 h.two
  have w1 := (yy).sub (a0)
  have a2 := ((h.t2).mul (h.t2) (by decide)).mul (h.v2) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := ((h.t2).mul (h.t4) (by decide)).mul_const 2 h.two
  have w5 := (w3).sub (a4)
  have a6 := ((h.t2).mul (h.v4) (by decide)).mul_const 2 h.two
  have w7 := (w5).sub (a6)
  have a8 := ((h.t4).mul (h.v2) (by decide)).mul_const 2 h.two
  have w9 := (w7).sub (a8)
  have a10 := ((h.v2).mul (h.w4) (by decide)).mul_const 2 h.two
  have w11 := (w9).sub (a10)
  have a12 := ((h.v4).mul (h.w2) (by decide)).mul_const 2 h.two
  have w13 := (w11).sub (a12)
  apply ((w13).div_const 3 h.three).transport
  · linear_combination -h.source.eq6/3-2*h.source.lo6/3
  ring

#print axioms Inputs.v6

theorem Inputs.t6 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 6 (T 6) (1/3*x.f) := by
  have yy : Trace v F C 6 (Y 26) (0) := h.y 26 (by decide)
  have w0 := (yy).add (h.l6)
  have a1 := (h.v2).mul (h.w4) (by decide)
  have w2 := (w0).add (a1)
  have a3 := (h.v4).mul (h.w2) (by decide)
  have w4 := (w2).add (a3)
  have a5 := ((h.t2).mul (h.t2) (by decide)).mul (h.v2) (by decide)
  have w6 := (w4).sub (a5)
  have a7 := ((h.t2).mul (h.t4) (by decide)).mul_const 2 h.two
  have w8 := (w6).sub (a7)
  have a9 := ((h.t2).mul (h.v4) (by decide)).mul_const 2 h.two
  have w10 := (w8).sub (a9)
  have a11 := ((h.t4).mul (h.v2) (by decide)).mul_const 2 h.two
  have w12 := (w10).sub (a11)
  apply ((w12).div_const 3 h.three).transport
  · linear_combination -h.source.eq6/3+h.source.lo6/3
  ring

#print axioms Inputs.t6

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

theorem Inputs.v7 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 7 (V 1) (- 1/4*x.y 29*x.d) := by
  have yy : Trace v F C 7 (Y 25) (0) := h.y 25 (by decide)
  have a0 := (h.l7).mul_const 2 h.two
  have w1 := (yy).sub (a0)
  have a2 := ((h.t2).mul (h.t2) (by decide)).mul (h.v3) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (((h.t2).mul (h.t3) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w5 := (w3).sub (a4)
  have a6 := ((h.t2).mul (h.t5) (by decide)).mul_const 2 h.two
  have w7 := (w5).sub (a6)
  have a8 := ((h.t2).mul (h.v5) (by decide)).mul_const 2 h.two
  have w9 := (w7).sub (a8)
  have a10 := ((h.t3).mul (h.t4) (by decide)).mul_const 2 h.two
  have w11 := (w9).sub (a10)
  have a12 := ((h.t3).mul (h.v4) (by decide)).mul_const 2 h.two
  have w13 := (w11).sub (a12)
  have a14 := ((h.t4).mul (h.v3) (by decide)).mul_const 2 h.two
  have w15 := (w13).sub (a14)
  have a16 := ((h.t5).mul (h.v2) (by decide)).mul_const 2 h.two
  have w17 := (w15).sub (a16)
  have a18 := ((h.v3).mul (h.w4) (by decide)).mul_const 2 h.two
  have w19 := (w17).sub (a18)
  have a20 := ((h.v4).mul (h.w3) (by decide)).mul_const 2 h.two
  have w21 := (w19).sub (a20)
  have a22 := ((h.v5).mul (h.w2) (by decide)).mul_const 2 h.two
  have w23 := (w21).sub (a22)
  apply ((w23).div_const 3 h.three).transport
  · linear_combination -h.source.eq7/3-2*h.source.lo7/3
  ring

#print axioms Inputs.v7

theorem Inputs.t7 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 7 (T 5) (1/4*x.y 29*x.d) := by
  have yy : Trace v F C 7 (Y 25) (0) := h.y 25 (by decide)
  have w0 := (yy).add (h.l7)
  have a1 := (h.v3).mul (h.w4) (by decide)
  have w2 := (w0).add (a1)
  have a3 := (h.v4).mul (h.w3) (by decide)
  have w4 := (w2).add (a3)
  have a5 := (h.v5).mul (h.w2) (by decide)
  have w6 := (w4).add (a5)
  have a7 := ((h.t2).mul (h.t2) (by decide)).mul (h.v3) (by decide)
  have w8 := (w6).sub (a7)
  have a9 := (((h.t2).mul (h.t3) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w10 := (w8).sub (a9)
  have a11 := ((h.t2).mul (h.t5) (by decide)).mul_const 2 h.two
  have w12 := (w10).sub (a11)
  have a13 := ((h.t2).mul (h.v5) (by decide)).mul_const 2 h.two
  have w14 := (w12).sub (a13)
  have a15 := ((h.t3).mul (h.t4) (by decide)).mul_const 2 h.two
  have w16 := (w14).sub (a15)
  have a17 := ((h.t3).mul (h.v4) (by decide)).mul_const 2 h.two
  have w18 := (w16).sub (a17)
  have a19 := ((h.t4).mul (h.v3) (by decide)).mul_const 2 h.two
  have w20 := (w18).sub (a19)
  have a21 := ((h.t5).mul (h.v2) (by decide)).mul_const 2 h.two
  have w22 := (w20).sub (a21)
  apply ((w22).div_const 3 h.three).transport
  · linear_combination -h.source.eq7/3+h.source.lo7/3
  ring

#print axioms Inputs.t7

theorem Inputs.v8 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 8 (V 0) (3*x.d^2) := by
  have yy : Trace v F C 8 (Y 24) (0) := h.y 24 (by decide)
  have a0 := ((h.t2).mul (h.t2) (by decide)).mul (h.v4) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (((h.t2).mul (h.t4) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w3 := (w1).sub (a2)
  have a4 := ((h.t2).mul (h.t6) (by decide)).mul_const 2 h.two
  have w5 := (w3).sub (a4)
  have a6 := ((h.t2).mul (h.v6) (by decide)).mul_const 2 h.two
  have w7 := (w5).sub (a6)
  have a8 := (h.t4).mul (h.t4) (by decide)
  have w9 := (w7).sub (a8)
  have a10 := ((h.t4).mul (h.v4) (by decide)).mul_const 2 h.two
  have w11 := (w9).sub (a10)
  have a12 := ((h.t6).mul (h.v2) (by decide)).mul_const 2 h.two
  have w13 := (w11).sub (a12)
  apply (w13).transport
  · linear_combination -h.source.eq8
  ring

#print axioms Inputs.v8

theorem Inputs.t9 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 9 (T 3) (1/24*x.y 29*x.f) := by
  have yy : Trace v F C 9 (Y 23) (0) := h.y 23 (by decide)
  have w0 := (yy).sub (h.p9)
  have a1 := ((h.t2).mul (h.t2) (by decide)).mul (h.v5) (by decide)
  have w2 := (w0).sub (a1)
  have a3 := (((h.t2).mul (h.t3) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w4 := (w2).sub (a3)
  have a5 := (((h.t2).mul (h.t4) (by decide)).mul (h.v3) (by decide)).mul_const 2 h.two
  have w6 := (w4).sub (a5)
  have a7 := (((h.t2).mul (h.t5) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w8 := (w6).sub (a7)
  have a9 := ((h.t2).mul (h.t7) (by decide)).mul_const 2 h.two
  have w10 := (w8).sub (a9)
  have a11 := ((h.t2).mul (h.v7) (by decide)).mul_const 2 h.two
  have w12 := (w10).sub (a11)
  have a13 := (((h.t3).mul (h.t4) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w14 := (w12).sub (a13)
  have a15 := ((h.t3).mul (h.t6) (by decide)).mul_const 2 h.two
  have w16 := (w14).sub (a15)
  have a17 := ((h.t3).mul (h.v6) (by decide)).mul_const 2 h.two
  have w18 := (w16).sub (a17)
  have a19 := ((h.t4).mul (h.t5) (by decide)).mul_const 2 h.two
  have w20 := (w18).sub (a19)
  have a21 := ((h.t4).mul (h.v5) (by decide)).mul_const 2 h.two
  have w22 := (w20).sub (a21)
  have a23 := ((h.t5).mul (h.v4) (by decide)).mul_const 2 h.two
  have w24 := (w22).sub (a23)
  have a25 := ((h.t6).mul (h.v3) (by decide)).mul_const 2 h.two
  have w26 := (w24).sub (a25)
  have a27 := ((h.t7).mul (h.v2) (by decide)).mul_const 2 h.two
  have w28 := (w26).sub (a27)
  apply ((w28).div_const 2 h.two).transport
  · linear_combination -h.source.eq9/2
  ring

#print axioms Inputs.t9

theorem Inputs.t10 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 10 (T 2) (x.d*x.f) := by
  have yy : Trace v F C 10 (Y 22) (0) := h.y 22 (by decide)
  have w0 := (yy).sub (h.p10)
  have a1 := ((h.t2).mul (h.t2) (by decide)).mul (h.v6) (by decide)
  have w2 := (w0).sub (a1)
  have a3 := (((h.t2).mul (h.t4) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w4 := (w2).sub (a3)
  have a5 := (((h.t2).mul (h.t6) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w6 := (w4).sub (a5)
  have a7 := ((h.t2).mul (h.v8) (by decide)).mul_const 2 h.two
  have w8 := (w6).sub (a7)
  have a9 := ((h.t4).mul (h.t4) (by decide)).mul (h.v2) (by decide)
  have w10 := (w8).sub (a9)
  have a11 := ((h.t4).mul (h.t6) (by decide)).mul_const 2 h.two
  have w12 := (w10).sub (a11)
  have a13 := ((h.t4).mul (h.v6) (by decide)).mul_const 2 h.two
  have w14 := (w12).sub (a13)
  have a15 := ((h.t6).mul (h.v4) (by decide)).mul_const 2 h.two
  have w16 := (w14).sub (a15)
  apply ((w16).div_const 2 h.two).transport
  · linear_combination -h.source.eq10/2
  ring

#print axioms Inputs.t10

omit chK in
theorem Inputs.p11 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 11 (P 9) (0) := by
  have a0 := (h.p9).mul (h.v2) (by decide)
  apply (a0).transport
  · linear_combination h.source.p11
  ring

#print axioms Inputs.p11

theorem Inputs.t11 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 11 (T 1) (0) := by
  have yy : Trace v F C 11 (Y 21) (0) := h.y 21 (by decide)
  have w0 := (yy).sub (h.p11)
  have a1 := (h.p9).mul (h.t2) (by decide)
  have w2 := (w0).sub (a1)
  have a3 := ((h.t2).mul (h.t2) (by decide)).mul (h.v7) (by decide)
  have w4 := (w2).sub (a3)
  have a5 := (((h.t2).mul (h.t3) (by decide)).mul (h.v6) (by decide)).mul_const 2 h.two
  have w6 := (w4).sub (a5)
  have a7 := (((h.t2).mul (h.t4) (by decide)).mul (h.v5) (by decide)).mul_const 2 h.two
  have w8 := (w6).sub (a7)
  have a9 := (((h.t2).mul (h.t5) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w10 := (w8).sub (a9)
  have a11 := (((h.t2).mul (h.t6) (by decide)).mul (h.v3) (by decide)).mul_const 2 h.two
  have w12 := (w10).sub (a11)
  have a13 := (((h.t2).mul (h.t7) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w14 := (w12).sub (a13)
  have a15 := ((h.t2).mul (h.t9) (by decide)).mul_const 2 h.two
  have w16 := (w14).sub (a15)
  have a17 := (((h.t3).mul (h.t4) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w18 := (w16).sub (a17)
  have a19 := (((h.t3).mul (h.t6) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w20 := (w18).sub (a19)
  have a21 := ((h.t3).mul (h.v8) (by decide)).mul_const 2 h.two
  have w22 := (w20).sub (a21)
  have a23 := ((h.t4).mul (h.t4) (by decide)).mul (h.v3) (by decide)
  have w24 := (w22).sub (a23)
  have a25 := (((h.t4).mul (h.t5) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w26 := (w24).sub (a25)
  have a27 := ((h.t4).mul (h.t7) (by decide)).mul_const 2 h.two
  have w28 := (w26).sub (a27)
  have a29 := ((h.t4).mul (h.v7) (by decide)).mul_const 2 h.two
  have w30 := (w28).sub (a29)
  have a31 := ((h.t5).mul (h.t6) (by decide)).mul_const 2 h.two
  have w32 := (w30).sub (a31)
  have a33 := ((h.t5).mul (h.v6) (by decide)).mul_const 2 h.two
  have w34 := (w32).sub (a33)
  have a35 := ((h.t6).mul (h.v5) (by decide)).mul_const 2 h.two
  have w36 := (w34).sub (a35)
  have a37 := ((h.t7).mul (h.v4) (by decide)).mul_const 2 h.two
  have w38 := (w36).sub (a37)
  have a39 := ((h.t9).mul (h.v2) (by decide)).mul_const 2 h.two
  have w40 := (w38).sub (a39)
  apply ((w40).div_const 2 h.two).transport
  · linear_combination -h.source.eq11/2
  ring

#print axioms Inputs.t11

structure Relation (Y T Q O : ℕ→K) : Prop where
  eq2 : Y 30=Q 18+T 10
  eq3 : Y 29=Q 17+T 9
  eq4 : Y 28=Q 18*T 10+Q 16+T 8
  eq5 : Y 27=Q 18*T 9+Q 17*T 10+Q 15+T 7
  eq6 : Y 26=Q 18*T 8+Q 16*T 10+Q 14+T 6
  eq7 : Y 25=Q 18*T 7+Q 17*T 8+Q 16*T 9+Q 15*T 10+Q 13+T 5
  eq8 : Y 24=Q 18*T 6+Q 16*T 8+Q 14*T 10+Q 12
  eq9 : Y 23=Q 18*T 5+Q 17*T 6+Q 16*T 7+Q 15*T 8+Q 14*T 9+Q 13*T 10+Q 11+T 3
  eq10 : Y 22=Q 10+Q 16*T 6+Q 14*T 8+Q 12*T 10+T 2
  eq11 : Y 21=Q 9+Q 18*T 3+Q 16*T 5+Q 15*T 6+Q 14*T 7+Q 13*T 8+Q 12*T 9+Q 11*T 10+T 1
  eq12 : Y 20=Q 10*T 10+Q 8+Q 18*T 2+Q 14*T 6+Q 12*T 8
  eq13 : Y 19=Q 10*T 9+Q 9*T 10+Q 7+Q 18*T 1+Q 17*T 2+Q 16*T 3+Q 14*T 5+Q 13*T 6+Q 12*T 7+Q 11*T 8
  eq14 : Y 18=Q 10*T 8+Q 8*T 10+Q 6+Q 16*T 2+Q 12*T 6
  eq15 : Y 17=Q 10*T 7+Q 9*T 8+Q 8*T 9+Q 7*T 10+Q 5+Q 16*T 1+Q 15*T 2+Q 14*T 3+Q 12*T 5+Q 11*T 6
  eq16 : Y 16=Q 10*T 6+Q 8*T 8+Q 6*T 10+Q 4+Q 14*T 2
  eq17 : Y 15=Q 10*T 5+Q 9*T 6+Q 8*T 7+Q 7*T 8+Q 6*T 9+Q 5*T 10+Q 3+Q 14*T 1+Q 13*T 2+Q 12*T 3
  eq18 : Y 14=Q 8*T 6+Q 6*T 8+Q 4*T 10+Q 2+Q 12*T 2
  eq19 : Y 13=Q 10*T 3+Q 8*T 5+Q 7*T 6+Q 6*T 7+Q 5*T 8+Q 4*T 9+Q 3*T 10+Q 1+Q 12*T 1+Q 11*T 2
  eq20 : Y 12=Q 10*T 2+Q 6*T 6+Q 4*T 8+Q 2*T 10+Q 0
  eq21 : Y 11=O 11+Q 10*T 1+Q 9*T 2+Q 8*T 3+Q 6*T 5+Q 5*T 6+Q 4*T 7+Q 3*T 8+Q 2*T 9+Q 1*T 10
  eq22 : Y 10=O 10+Q 8*T 2+Q 4*T 6+Q 2*T 8+Q 0*T 10
  eq23 : Y 9=O 9+Q 8*T 1+Q 7*T 2+Q 6*T 3+Q 4*T 5+Q 3*T 6+Q 2*T 7+Q 1*T 8+Q 0*T 9
  eq24 : Y 8=O 8+Q 6*T 2+Q 2*T 6+Q 0*T 8
  eq25 : Y 7=O 7+Q 6*T 1+Q 5*T 2+Q 4*T 3+Q 2*T 5+Q 1*T 6+Q 0*T 7
  eq26 : Y 6=O 6+Q 4*T 2+Q 0*T 6
  eq27 : Y 5=O 5+Q 4*T 1+Q 3*T 2+Q 2*T 3+Q 0*T 5
  eq29 : Y 3=O 3+Q 2*T 1+Q 1*T 2+Q 0*T 3

#print axioms Relation

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
