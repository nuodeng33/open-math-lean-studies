import SecondPoleLinkPeakExtraEdge

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable [chK : CharZero K]
include chK
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {F C : Γ} {x : Upper.Raw K} {Y T V W P L : ℕ→K}

theorem Inputs.p14 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 14 (P 6) (2*x.d^2*x.f) := by
  have yy : Trace v F C 14 (Y 18) (0) := h.y 18 (by decide)
  have a0 := (h.p10).mul (h.t4) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (h.p12).mul (h.t2) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (((h.t10).mul (h.t2) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w5 := (w3).sub (a4)
  have a6 := ((h.t10).mul (h.t4) (by decide)).mul_const 2 h.two
  have w7 := (w5).sub (a6)
  have a8 := ((h.t10).mul (h.v4) (by decide)).mul_const 2 h.two
  have w9 := (w7).sub (a8)
  have a10 := (((h.t2).mul (h.t4) (by decide)).mul (h.v8) (by decide)).mul_const 2 h.two
  have w11 := (w9).sub (a10)
  have a12 := (((h.t2).mul (h.t6) (by decide)).mul (h.v6) (by decide)).mul_const 2 h.two
  have w13 := (w11).sub (a12)
  have a14 := ((h.t4).mul (h.t4) (by decide)).mul (h.v6) (by decide)
  have w15 := (w13).sub (a14)
  have a16 := (((h.t4).mul (h.t6) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w17 := (w15).sub (a16)
  have a18 := ((h.t6).mul (h.t6) (by decide)).mul (h.v2) (by decide)
  have w19 := (w17).sub (a18)
  have a20 := ((h.t6).mul (h.v8) (by decide)).mul_const 2 h.two
  have w21 := (w19).sub (a20)
  apply (w21).transport
  · linear_combination -h.source.eq14
  ring

#print axioms Inputs.p14

theorem Inputs.p15 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 15 (P 5) (- x.y 29*x.d^3+1/24*x.y 29*x.f^2) := by
  have yy : Trace v F C 15 (Y 17) (0) := h.y 17 (by decide)
  have a0 := (h.p10).mul (h.t5) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (h.p11).mul (h.t4) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (h.p12).mul (h.t3) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (h.p13).mul (h.t2) (by decide)
  have w7 := (w5).sub (a6)
  have a8 := (h.p9).mul (h.t6) (by decide)
  have w9 := (w7).sub (a8)
  have a10 := (((h.t10).mul (h.t2) (by decide)).mul (h.v3) (by decide)).mul_const 2 h.two
  have w11 := (w9).sub (a10)
  have a12 := (((h.t10).mul (h.t3) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w13 := (w11).sub (a12)
  have a14 := ((h.t10).mul (h.t5) (by decide)).mul_const 2 h.two
  have w15 := (w13).sub (a14)
  have a16 := ((h.t10).mul (h.v5) (by decide)).mul_const 2 h.two
  have w17 := (w15).sub (a16)
  have a18 := (((h.t11).mul (h.t2) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w19 := (w17).sub (a18)
  have a20 := ((h.t11).mul (h.t4) (by decide)).mul_const 2 h.two
  have w21 := (w19).sub (a20)
  have a22 := ((h.t11).mul (h.v4) (by decide)).mul_const 2 h.two
  have w23 := (w21).sub (a22)
  have a24 := (((h.t2).mul (h.t5) (by decide)).mul (h.v8) (by decide)).mul_const 2 h.two
  have w25 := (w23).sub (a24)
  have a26 := (((h.t2).mul (h.t6) (by decide)).mul (h.v7) (by decide)).mul_const 2 h.two
  have w27 := (w25).sub (a26)
  have a28 := (((h.t2).mul (h.t7) (by decide)).mul (h.v6) (by decide)).mul_const 2 h.two
  have w29 := (w27).sub (a28)
  have a30 := (((h.t2).mul (h.t9) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w31 := (w29).sub (a30)
  have a32 := (((h.t3).mul (h.t4) (by decide)).mul (h.v8) (by decide)).mul_const 2 h.two
  have w33 := (w31).sub (a32)
  have a34 := (((h.t3).mul (h.t6) (by decide)).mul (h.v6) (by decide)).mul_const 2 h.two
  have w35 := (w33).sub (a34)
  have a36 := ((h.t4).mul (h.t4) (by decide)).mul (h.v7) (by decide)
  have w37 := (w35).sub (a36)
  have a38 := (((h.t4).mul (h.t5) (by decide)).mul (h.v6) (by decide)).mul_const 2 h.two
  have w39 := (w37).sub (a38)
  have a40 := (((h.t4).mul (h.t6) (by decide)).mul (h.v5) (by decide)).mul_const 2 h.two
  have w41 := (w39).sub (a40)
  have a42 := (((h.t4).mul (h.t7) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w43 := (w41).sub (a42)
  have a44 := (((h.t4).mul (h.t9) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w45 := (w43).sub (a44)
  have a46 := (((h.t5).mul (h.t6) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w47 := (w45).sub (a46)
  have a48 := ((h.t6).mul (h.t6) (by decide)).mul (h.v3) (by decide)
  have w49 := (w47).sub (a48)
  have a50 := (((h.t6).mul (h.t7) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w51 := (w49).sub (a50)
  have a52 := ((h.t6).mul (h.t9) (by decide)).mul_const 2 h.two
  have w53 := (w51).sub (a52)
  have a54 := ((h.t7).mul (h.v8) (by decide)).mul_const 2 h.two
  have w55 := (w53).sub (a54)
  have a56 := ((h.t9).mul (h.v6) (by decide)).mul_const 2 h.two
  have w57 := (w55).sub (a56)
  apply (w57).transport
  · linear_combination -h.source.eq15
  ring

#print axioms Inputs.p15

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

theorem Inputs.p16 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 16 (P 4) (x.d^4+x.d*x.f^2) := by
  have yy : Trace v F C 16 (Y 16) (0) := h.y 16 (by decide)
  have a0 := (h.p10).mul (h.t6) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (h.p12).mul (h.t4) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (h.p14).mul (h.t2) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (((h.t10).mul (h.t2) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w7 := (w5).sub (a6)
  have a8 := (((h.t10).mul (h.t4) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w9 := (w7).sub (a8)
  have a10 := ((h.t10).mul (h.t6) (by decide)).mul_const 2 h.two
  have w11 := (w9).sub (a10)
  have a12 := ((h.t10).mul (h.v6) (by decide)).mul_const 2 h.two
  have w13 := (w11).sub (a12)
  have a14 := (((h.t2).mul (h.t6) (by decide)).mul (h.v8) (by decide)).mul_const 2 h.two
  have w15 := (w13).sub (a14)
  have a16 := ((h.t4).mul (h.t4) (by decide)).mul (h.v8) (by decide)
  have w17 := (w15).sub (a16)
  have a18 := (((h.t4).mul (h.t6) (by decide)).mul (h.v6) (by decide)).mul_const 2 h.two
  have w19 := (w17).sub (a18)
  have a20 := ((h.t6).mul (h.t6) (by decide)).mul (h.v4) (by decide)
  have w21 := (w19).sub (a20)
  apply (w21).transport
  · linear_combination -h.source.eq16
  ring

#print axioms Inputs.p16

theorem Inputs.p17 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 17 (P 3) (1/4*x.y 29*x.d^2*x.f) := by
  have yy : Trace v F C 17 (Y 15) (0) := h.y 15 (by decide)
  have a0 := (h.p10).mul (h.t7) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (h.p11).mul (h.t6) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (h.p12).mul (h.t5) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (h.p13).mul (h.t4) (by decide)
  have w7 := (w5).sub (a6)
  have a8 := (h.p14).mul (h.t3) (by decide)
  have w9 := (w7).sub (a8)
  have a10 := (h.p15).mul (h.t2) (by decide)
  have w11 := (w9).sub (a10)
  have a12 := (((h.t10).mul (h.t2) (by decide)).mul (h.v5) (by decide)).mul_const 2 h.two
  have w13 := (w11).sub (a12)
  have a14 := (((h.t10).mul (h.t3) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w15 := (w13).sub (a14)
  have a16 := (((h.t10).mul (h.t4) (by decide)).mul (h.v3) (by decide)).mul_const 2 h.two
  have w17 := (w15).sub (a16)
  have a18 := (((h.t10).mul (h.t5) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w19 := (w17).sub (a18)
  have a20 := ((h.t10).mul (h.t7) (by decide)).mul_const 2 h.two
  have w21 := (w19).sub (a20)
  have a22 := ((h.t10).mul (h.v7) (by decide)).mul_const 2 h.two
  have w23 := (w21).sub (a22)
  have a24 := (((h.t11).mul (h.t2) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w25 := (w23).sub (a24)
  have a26 := (((h.t11).mul (h.t4) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w27 := (w25).sub (a26)
  have a28 := ((h.t11).mul (h.t6) (by decide)).mul_const 2 h.two
  have w29 := (w27).sub (a28)
  have a30 := ((h.t11).mul (h.v6) (by decide)).mul_const 2 h.two
  have w31 := (w29).sub (a30)
  have a32 := (((h.t2).mul (h.t7) (by decide)).mul (h.v8) (by decide)).mul_const 2 h.two
  have w33 := (w31).sub (a32)
  have a34 := (((h.t2).mul (h.t9) (by decide)).mul (h.v6) (by decide)).mul_const 2 h.two
  have w35 := (w33).sub (a34)
  have a36 := (((h.t3).mul (h.t6) (by decide)).mul (h.v8) (by decide)).mul_const 2 h.two
  have w37 := (w35).sub (a36)
  have a38 := (((h.t4).mul (h.t5) (by decide)).mul (h.v8) (by decide)).mul_const 2 h.two
  have w39 := (w37).sub (a38)
  have a40 := (((h.t4).mul (h.t6) (by decide)).mul (h.v7) (by decide)).mul_const 2 h.two
  have w41 := (w39).sub (a40)
  have a42 := (((h.t4).mul (h.t7) (by decide)).mul (h.v6) (by decide)).mul_const 2 h.two
  have w43 := (w41).sub (a42)
  have a44 := (((h.t4).mul (h.t9) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w45 := (w43).sub (a44)
  have a46 := (((h.t5).mul (h.t6) (by decide)).mul (h.v6) (by decide)).mul_const 2 h.two
  have w47 := (w45).sub (a46)
  have a48 := ((h.t6).mul (h.t6) (by decide)).mul (h.v5) (by decide)
  have w49 := (w47).sub (a48)
  have a50 := (((h.t6).mul (h.t7) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w51 := (w49).sub (a50)
  have a52 := (((h.t6).mul (h.t9) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w53 := (w51).sub (a52)
  have a54 := ((h.t9).mul (h.v8) (by decide)).mul_const 2 h.two
  have w55 := (w53).sub (a54)
  apply (w55).transport
  · linear_combination -h.source.eq17
  ring

#print axioms Inputs.p17

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
