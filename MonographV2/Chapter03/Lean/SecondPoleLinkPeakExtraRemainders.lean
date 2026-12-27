import SecondPoleLinkPeakExtraLong1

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

theorem Relation.q16 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 16 (Q 4) (x.d^4+1/3*x.d*x.f^2) := by
  have yy : Trace v F C 16 (Y 16) (0) := h.y 16 (by decide)
  have a0 := (l.q10 h).mul (h.t6) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q12 h).mul (h.t4) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q14 h).mul (h.t2) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q6 h).mul (h.t10) (by decide)
  have w7 := (w5).sub (a6)
  apply (w7).transport
  · linear_combination -l.eq16
  ring

#print axioms Relation.q16

theorem Relation.q17 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 17 (Q 3) (1/8*x.y 29*x.d^2*x.f) := by
  have yy : Trace v F C 17 (Y 15) (0) := h.y 15 (by decide)
  have a0 := (l.q10 h).mul (h.t7) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q11 h).mul (h.t6) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q12 h).mul (h.t5) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q13 h).mul (h.t4) (by decide)
  have w7 := (w5).sub (a6)
  have a8 := (l.q14 h).mul (h.t3) (by decide)
  have w9 := (w7).sub (a8)
  have a10 := (l.q15 h).mul (h.t2) (by decide)
  have w11 := (w9).sub (a10)
  have a12 := (l.q6 h).mul (h.t11) (by decide)
  have w13 := (w11).sub (a12)
  have a14 := (l.q7 h).mul (h.t10) (by decide)
  have w15 := (w13).sub (a14)
  have a16 := (l.q8 h).mul (h.t9) (by decide)
  have w17 := (w15).sub (a16)
  apply (w17).transport
  · linear_combination -l.eq17
  ring

#print axioms Relation.q17

theorem Relation.q18 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 18 (Q 2) (- 5/3*x.d^3*x.f- 1/27*x.f^3) := by
  have yy : Trace v F C 18 (Y 14) (0) := h.y 14 (by decide)
  have a0 := (l.q12 h).mul (h.t6) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q14 h).mul (h.t4) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q16 h).mul (h.t2) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q8 h).mul (h.t10) (by decide)
  have w7 := (w5).sub (a6)
  apply (w7).transport
  · linear_combination -l.eq18
  ring

#print axioms Relation.q18

theorem Relation.q19 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 19 (Q 1) (1/8*x.y 29*x.d^4) := by
  have yy : Trace v F C 19 (Y 13) (0) := h.y 13 (by decide)
  have a0 := (l.q10 h).mul (h.t9) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q12 h).mul (h.t7) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q13 h).mul (h.t6) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q14 h).mul (h.t5) (by decide)
  have w7 := (w5).sub (a6)
  have a8 := (l.q15 h).mul (h.t4) (by decide)
  have w9 := (w7).sub (a8)
  have a10 := (l.q16 h).mul (h.t3) (by decide)
  have w11 := (w9).sub (a10)
  have a12 := (l.q17 h).mul (h.t2) (by decide)
  have w13 := (w11).sub (a12)
  have a14 := (l.q8 h).mul (h.t11) (by decide)
  have w15 := (w13).sub (a14)
  have a16 := (l.q9 h).mul (h.t10) (by decide)
  have w17 := (w15).sub (a16)
  apply (w17).transport
  · linear_combination -l.eq19
  ring

#print axioms Relation.q19

theorem Relation.q20 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 20 (Q 0) (- x.d^5- 1/3*x.d^2*x.f^2) := by
  have yy : Trace v F C 20 (Y 12) (0) := h.y 12 (by decide)
  have a0 := (l.q10 h).mul (h.t10) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q14 h).mul (h.t6) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q16 h).mul (h.t4) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q18 h).mul (h.t2) (by decide)
  have w7 := (w5).sub (a6)
  apply (w7).transport
  · linear_combination -l.eq20
  ring

#print axioms Relation.q20

theorem Relation.o21 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 21 (O 11) (1/216*x.y 29*x.f^3) := by
  have yy : Trace v F C 21 (Y 11) (0) := h.y 11 (by decide)
  have a0 := (l.q10 h).mul (h.t11) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q11 h).mul (h.t10) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q12 h).mul (h.t9) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q14 h).mul (h.t7) (by decide)
  have w7 := (w5).sub (a6)
  have a8 := (l.q15 h).mul (h.t6) (by decide)
  have w9 := (w7).sub (a8)
  have a10 := (l.q16 h).mul (h.t5) (by decide)
  have w11 := (w9).sub (a10)
  have a12 := (l.q17 h).mul (h.t4) (by decide)
  have w13 := (w11).sub (a12)
  have a14 := (l.q18 h).mul (h.t3) (by decide)
  have w15 := (w13).sub (a14)
  have a16 := (l.q19 h).mul (h.t2) (by decide)
  have w17 := (w15).sub (a16)
  apply (w17).transport
  · linear_combination -l.eq21
  ring

#print axioms Relation.o21

theorem Relation.o22 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 22 (O 10) (7/3*x.d^4*x.f- 5/27*x.d*x.f^3) := by
  have yy : Trace v F C 22 (Y 10) (0) := h.y 10 (by decide)
  have a0 := (l.q12 h).mul (h.t10) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q16 h).mul (h.t6) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q18 h).mul (h.t4) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q20 h).mul (h.t2) (by decide)
  have w7 := (w5).sub (a6)
  apply (w7).transport
  · linear_combination -l.eq22
  ring

#print axioms Relation.o22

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

theorem Relation.o23 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 23 (O 9) (1/24*x.y 29*x.d^2*x.f^2) := by
  have yy : Trace v F C 23 (Y 9) (0) := h.y 9 (by decide)
  have a0 := (l.q12 h).mul (h.t11) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q13 h).mul (h.t10) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q14 h).mul (h.t9) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q16 h).mul (h.t7) (by decide)
  have w7 := (w5).sub (a6)
  have a8 := (l.q17 h).mul (h.t6) (by decide)
  have w9 := (w7).sub (a8)
  have a10 := (l.q18 h).mul (h.t5) (by decide)
  have w11 := (w9).sub (a10)
  have a12 := (l.q19 h).mul (h.t4) (by decide)
  have w13 := (w11).sub (a12)
  have a14 := (l.q20 h).mul (h.t3) (by decide)
  have w15 := (w13).sub (a14)
  apply (w15).transport
  · linear_combination -l.eq23
  ring

#print axioms Relation.o23

theorem Relation.o24 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 24 (O 8) (x.d^6- 1/9*x.d^3*x.f^2+1/81*x.f^4) := by
  have yy : Trace v F C 24 (Y 8) (0) := h.y 8 (by decide)
  have a0 := (l.q14 h).mul (h.t10) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q18 h).mul (h.t6) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q20 h).mul (h.t4) (by decide)
  have w5 := (w3).sub (a4)
  apply (w5).transport
  · linear_combination -l.eq24
  ring

#print axioms Relation.o24

theorem Relation.o25 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 25 (O 7) (7/12*x.y 29*x.d^4*x.f- 1/54*x.y 29*x.d*x.f^3) := by
  have yy : Trace v F C 25 (Y 7) (0) := h.y 7 (by decide)
  have a0 := (l.q14 h).mul (h.t11) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q15 h).mul (h.t10) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q16 h).mul (h.t9) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q18 h).mul (h.t7) (by decide)
  have w7 := (w5).sub (a6)
  have a8 := (l.q19 h).mul (h.t6) (by decide)
  have w9 := (w7).sub (a8)
  have a10 := (l.q20 h).mul (h.t5) (by decide)
  have w11 := (w9).sub (a10)
  apply (w11).transport
  · linear_combination -l.eq25
  ring

#print axioms Relation.o25

theorem Relation.o26 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 26 (O 6) (- 2/3*x.d^5*x.f- 2/9*x.d^2*x.f^3) := by
  have yy : Trace v F C 26 (Y 6) (0) := h.y 6 (by decide)
  have a0 := (l.q16 h).mul (h.t10) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q20 h).mul (h.t6) (by decide)
  have w3 := (w1).sub (a2)
  apply (w3).transport
  · linear_combination -l.eq26
  ring

#print axioms Relation.o26

theorem Relation.o27 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 27 (O 5) (1/4*x.y 29*x.d^6+1/36*x.y 29*x.d^3*x.f^2+1/648*x.y 29*x.f^4) := by
  have yy : Trace v F C 27 (Y 5) (0) := h.y 5 (by decide)
  have a0 := (l.q16 h).mul (h.t11) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q17 h).mul (h.t10) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q18 h).mul (h.t9) (by decide)
  have w5 := (w3).sub (a4)
  have a6 := (l.q20 h).mul (h.t7) (by decide)
  have w7 := (w5).sub (a6)
  apply (w7).transport
  · linear_combination -l.eq27
  ring

#print axioms Relation.o27

theorem Relation.o29 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 29 (O 3) (- 1/12*x.y 29*x.d^5*x.f+1/72*x.y 29*x.d^2*x.f^3) := by
  have yy : Trace v F C 29 (Y 3) (0) := h.y 3 (by decide)
  have a0 := (l.q18 h).mul (h.t11) (by decide)
  have w1 := (yy).sub (a0)
  have a2 := (l.q19 h).mul (h.t10) (by decide)
  have w3 := (w1).sub (a2)
  have a4 := (l.q20 h).mul (h.t9) (by decide)
  have w5 := (w3).sub (a4)
  apply (w5).transport
  · linear_combination -l.eq29
  ring

#print axioms Relation.o29

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {F C : Γ} {x : Upper.Raw K} {Y T V W P L : ℕ→K}

theorem interior {μ b t : K} {j n : ℕ} {D : Γ} (h : Trace v F C n t b)
    (u : v μ^(3*j)*width F C n<D^3) : Upper.Decays v μ j D t := by
  unfold Upper.Decays
  by_contra! k
  have a := pow_le_pow_left₀ zero_le k 3
  rw [map_mul,map_pow,mul_pow,←pow_mul,mul_comm j] at a
  exact u.not_ge (a.trans (mul_le_mul_of_nonneg_left h.bound zero_le))

theorem boundary {μ b t : K} {j n : ℕ} {D : Γ} (p : 0<v μ) (h : Trace v F C n t b)
    (u : v μ^(3*j)*width F C n≤D^3) : Upper.Decays v μ j D (t-b) := by
  unfold Upper.Decays
  by_contra! k
  have a := pow_le_pow_left₀ zero_le k 3
  rw [map_mul,map_pow,mul_pow,←pow_mul,mul_comm j] at a
  exact (mul_lt_mul_of_pos_left h.error (pow_pos p (3*j))).not_ge (u.trans a)

theorem quotient_errors [CharZero K] {μ : K} {A B : Γ} {Q O : ℕ→K}
    (h : Inputs v F (cost (v μ) B F) x Y T V W P L) (k : Relation Y T Q O)
    (m : Rate (v μ) A B F) :
    Upper.Decays v μ 4 (A*B) (O 11-1/216*x.y 29*x.f^3) ∧
    Upper.Decays v μ 5 A (O 10) ∧ Upper.Decays v μ 5 B (O 9) ∧
    Upper.Decays v μ 5 (A*B) (O 7) ∧ Upper.Decays v μ 6 A (O 6) ∧
    Upper.Decays v μ 6 B (O 5) ∧ Upper.Decays v μ 6 (A*B) (O 3) := by
  refine ⟨boundary m.pos (k.o21 h) m.principal,interior (k.o22 h) m.even_minor,
    interior (k.o23 h) m.odd_minor,interior (k.o25 h) m.odd_next,
    interior (k.o26 h) ?_,interior (k.o27 h) ?_,interior (k.o29 h) ?_⟩
  · have e := m.step m.even_minor
    rw [←pow_add] at e
    exact e
  · have e := m.step m.odd_minor
    rw [mul_assoc (cost _ _ _),←pow_add] at e
    exact e
  have e := m.step m.odd_next
  rw [mul_assoc (cost _ _ _),←pow_add] at e
  exact e

#print axioms interior
#print axioms boundary
#print axioms quotient_errors
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
