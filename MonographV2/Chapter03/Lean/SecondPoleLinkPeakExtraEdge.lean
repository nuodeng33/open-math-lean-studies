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

theorem Inputs.l8 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 8 (L 4) (3*x.d^2) := by
  have a0 := (h.v4).mul (h.w4) (by decide)
  have a1 := (h.v6).mul (h.w2) (by decide)
  have w2 := ((a0).neg).sub (a1)
  have w3 := (w2).sub (h.v8)
  apply (w3).transport
  · linear_combination -h.source.lo8
  ring

#print axioms Inputs.l8

theorem Inputs.l9 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 9 (L 3) (1/8*x.y 29*x.f) := by
  have a0 := (h.v5).mul (h.w4) (by decide)
  have w1 := (h.t9).sub (a0)
  have a2 := (h.v6).mul (h.w3) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (h.v7).mul (h.w2) (by decide)
  have w5 := (w3).sub (a4)
  apply (w5).transport
  · linear_combination -h.source.lo9
  ring

#print axioms Inputs.l9

theorem Inputs.l10 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 10 (L 2) (3*x.d*x.f) := by
  have a0 := (h.v6).mul (h.w4) (by decide)
  have w1 := (h.t10).sub (a0)
  have a2 := (h.v8).mul (h.w2) (by decide)
  have w3 := (w1).sub (a2)
  apply (w3).transport
  · linear_combination -h.source.lo10
  ring

#print axioms Inputs.l10

theorem Inputs.l11 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 11 (L 1) (3/8*x.y 29*x.d^2) := by
  have a0 := (h.v7).mul (h.w4) (by decide)
  have w1 := (h.t11).sub (a0)
  have a2 := (h.v8).mul (h.w3) (by decide)
  have w3 := (w1).sub (a2)
  apply (w3).transport
  · linear_combination -h.source.lo11
  ring

#print axioms Inputs.l11

theorem Inputs.p12 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 12 (P 8) (- 4*x.d^3+1/3*x.f^2) := by
  have yy : Trace v F C 12 (Y 20) (0) := h.y 20 (by decide)
  have a0 := (h.p10).mul (h.t2) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := ((h.t10).mul (h.t2) (by decide)).mul_const 2 h.two
  have w3 := (w1).sub (a2)
  have a4 := ((h.t10).mul (h.v2) (by decide)).mul_const 2 h.two
  have w5 := (w3).sub (a4)
  have a6 := ((h.t2).mul (h.t2) (by decide)).mul (h.v8) (by decide)
  have w7 := (w5).sub (a6)
  have a8 := (((h.t2).mul (h.t4) (by decide)).mul (h.v6) (by decide)).mul_const 2 h.two
  have w9 := (w7).sub (a8)
  have a10 := (((h.t2).mul (h.t6) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w11 := (w9).sub (a10)
  have a12 := ((h.t4).mul (h.t4) (by decide)).mul (h.v4) (by decide)
  have w13 := (w11).sub (a12)
  have a14 := (((h.t4).mul (h.t6) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w15 := (w13).sub (a14)
  have a16 := ((h.t4).mul (h.v8) (by decide)).mul_const 2 h.two
  have w17 := (w15).sub (a16)
  have a18 := (h.t6).mul (h.t6) (by decide)
  have w19 := (w17).sub (a18)
  have a20 := ((h.t6).mul (h.v6) (by decide)).mul_const 2 h.two
  have w21 := (w19).sub (a20)
  apply (w21).transport
  · linear_combination -h.source.eq12
  ring

#print axioms Inputs.p12

theorem Inputs.p13 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 13 (P 7) (0) := by
  have yy : Trace v F C 13 (Y 19) (0) := h.y 19 (by decide)
  have a0 := (h.p10).mul (h.t3) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (h.p11).mul (h.t2) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (h.p9).mul (h.t4) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := ((h.t10).mul (h.t3) (by decide)).mul_const 2 h.two
  have w7 := (w5).sub (a6)
  have a8 := ((h.t10).mul (h.v3) (by decide)).mul_const 2 h.two
  have w9 := (w7).sub (a8)
  have a10 := ((h.t11).mul (h.t2) (by decide)).mul_const 2 h.two
  have w11 := (w9).sub (a10)
  have a12 := ((h.t11).mul (h.v2) (by decide)).mul_const 2 h.two
  have w13 := (w11).sub (a12)
  have a14 := (((h.t2).mul (h.t3) (by decide)).mul (h.v8) (by decide)).mul_const 2 h.two
  have w15 := (w13).sub (a14)
  have a16 := (((h.t2).mul (h.t4) (by decide)).mul (h.v7) (by decide)).mul_const 2 h.two
  have w17 := (w15).sub (a16)
  have a18 := (((h.t2).mul (h.t5) (by decide)).mul (h.v6) (by decide)).mul_const 2 h.two
  have w19 := (w17).sub (a18)
  have a20 := (((h.t2).mul (h.t6) (by decide)).mul (h.v5) (by decide)).mul_const 2 h.two
  have w21 := (w19).sub (a20)
  have a22 := (((h.t2).mul (h.t7) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w23 := (w21).sub (a22)
  have a24 := (((h.t2).mul (h.t9) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w25 := (w23).sub (a24)
  have a26 := (((h.t3).mul (h.t4) (by decide)).mul (h.v6) (by decide)).mul_const 2 h.two
  have w27 := (w25).sub (a26)
  have a28 := (((h.t3).mul (h.t6) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w29 := (w27).sub (a28)
  have a30 := ((h.t4).mul (h.t4) (by decide)).mul (h.v5) (by decide)
  have w31 := (w29).sub (a30)
  have a32 := (((h.t4).mul (h.t5) (by decide)).mul (h.v4) (by decide)).mul_const 2 h.two
  have w33 := (w31).sub (a32)
  have a34 := (((h.t4).mul (h.t6) (by decide)).mul (h.v3) (by decide)).mul_const 2 h.two
  have w35 := (w33).sub (a34)
  have a36 := (((h.t4).mul (h.t7) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w37 := (w35).sub (a36)
  have a38 := ((h.t4).mul (h.t9) (by decide)).mul_const 2 h.two
  have w39 := (w37).sub (a38)
  have a40 := (((h.t5).mul (h.t6) (by decide)).mul (h.v2) (by decide)).mul_const 2 h.two
  have w41 := (w39).sub (a40)
  have a42 := ((h.t5).mul (h.v8) (by decide)).mul_const 2 h.two
  have w43 := (w41).sub (a42)
  have a44 := ((h.t6).mul (h.t7) (by decide)).mul_const 2 h.two
  have w45 := (w43).sub (a44)
  have a46 := ((h.t6).mul (h.v7) (by decide)).mul_const 2 h.two
  have w47 := (w45).sub (a46)
  have a48 := ((h.t7).mul (h.v6) (by decide)).mul_const 2 h.two
  have w49 := (w47).sub (a48)
  have a50 := ((h.t9).mul (h.v4) (by decide)).mul_const 2 h.two
  have w51 := (w49).sub (a50)
  apply (w51).transport
  · linear_combination -h.source.eq13
  ring

#print axioms Inputs.p13

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {F C : Γ} {x : Upper.Raw K} {Y T V W P L : ℕ→K}

theorem weights {a b A μ : K} (h : v μ^3*F^2<1) (ha : v A^3<F)
    (e : Trace v F C 2 a b) : v (μ*A*a)<1 := by
  have g : v a^3≤F := by
    have u : v a^3≤F^1 := e.bound
    rwa [pow_one] at u
  by_contra! k
  have p : 1≤v (μ*A*a)^3 := one_le_pow₀ k
  rw [map_mul,map_mul,mul_pow,mul_pow,mul_assoc] at p
  rw [sq] at h
  exact h.not_ge (p.trans (mul_le_mul_of_nonneg_left (mul_le_mul ha.le g zero_le zero_le) zero_le))

theorem weights4 {a b μ : K} (h : v μ^3*F^2<1) (e : Trace v F C 4 a b) : v (μ*a)<1 := by
  by_contra! k
  have p : 1≤v (μ*a)^3 := one_le_pow₀ k
  rw [map_mul,mul_pow] at p
  exact h.not_ge (p.trans (mul_le_mul_of_nonneg_left e.bound zero_le))

theorem weights12 {a b μ : K} (h : v μ^3*F^2<1) (e : Trace v F C 12 a b) :
    v (μ^3*a)<1 := by
  by_contra! k
  have p : 1≤v (μ^3*a)^3 := one_le_pow₀ k
  rw [map_mul,map_pow,mul_pow] at p
  have g : v a^3≤(F^2)^3 := by
    rw [←pow_mul]
    exact e.bound
  have l := pow_lt_one₀ zero_le h (by decide : (3:ℕ)≠0)
  rw [mul_pow] at l
  exact l.not_ge (p.trans (mul_le_mul_of_nonneg_left g zero_le))

theorem edges [CharZero K] {A μ : K} (h : v μ^3*F^2<1) (ha : v A^3<F)
    (e : Inputs v F C x Y T V W P L) :
    v (μ*A*W 2)<1 ∧ v (μ*A*V 6)<1 ∧ v (μ*(V 6*W 2+W 0))<1 ∧
      v (μ^3*P 8)<1 := by
  refine ⟨weights h ha e.w2,weights h ha e.v2,?_,weights12 h e.p12⟩
  rw [mul_add]
  exact v.map_add_lt (weights4 h (e.v2.mul e.w2 (by decide))) (weights4 h e.w4)

#print axioms weights
#print axioms weights4
#print axioms weights12
#print axioms edges
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
