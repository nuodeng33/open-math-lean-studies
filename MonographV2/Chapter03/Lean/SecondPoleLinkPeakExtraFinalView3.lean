import SecondPoleLinkPeakExtraFinalView1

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
theorem viewO3 (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    v (termO3 V W O)^3≤width F C 29 := by
  have u0 := ((((((l.o24 h)).mul (h.v2) (by decide)).mul (h.v3) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two
  have u1 := u0.add ((((((l.o24 h)).mul (h.v2) (by decide)).mul (h.w3) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u2 := u1.add ((((((l.o24 h)).mul (h.v3) (by decide)).mul (h.w2) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u3 := u2.sub (((l.o24 h)).mul (h.v5) (by decide))
  have u4 := u3.sub (((((((l.o26 h)).mul (h.v3) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u5 := u4.sub (((((l.o26 h)).mul (h.w3) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u6 := u5.sub (((((((l.o27 h)).mul (h.v2) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u7 := u6.sub (((((l.o27 h)).mul (h.w2) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u8 := u7.add ((l.o29 h))
  have b := u8.bound
  convert b using 3
  unfold termO3
  ring

#print axioms viewO3

theorem viewT3 (k : Tail T V P Q) (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 21 (termT3 T V W P) (0) := by
  have u0 := (((((((h.p12)).mul (h.t4) (by decide)).mul (h.v2) (by decide)).mul (h.v3) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two
  have u1 := u0.add (((((((h.p12)).mul (h.t4) (by decide)).mul (h.v2) (by decide)).mul (h.w3) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u2 := u1.add (((((((h.p12)).mul (h.t4) (by decide)).mul (h.v3) (by decide)).mul (h.w2) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u3 := u2.sub ((((h.p12)).mul (h.t4) (by decide)).mul (h.v5) (by decide))
  have u4 := u3.sub ((((((((h.p12)).mul (h.t6) (by decide)).mul (h.v3) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u5 := u4.sub ((((((h.p12)).mul (h.t6) (by decide)).mul (h.w3) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u6 := u5.sub ((((((((h.p12)).mul (h.t7) (by decide)).mul (h.v2) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u7 := u6.sub ((((((h.p12)).mul (h.t7) (by decide)).mul (h.w2) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u8 := u7.add (((h.p12)).mul (h.t9) (by decide))
  have u9 := u8.sub ((((((((h.p12)).mul (h.v2) (by decide)).mul (h.v3) (by decide)).mul (h.w4) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two)
  have u10 := u9.sub (((((((h.p12)).mul (h.v2) (by decide)).mul (h.w3) (by decide)).mul (h.w4) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u11 := u10.sub (((((((h.p12)).mul (h.v3) (by decide)).mul (h.w2) (by decide)).mul (h.w4) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u12 := u11.add ((((h.p12)).mul (h.v5) (by decide)).mul (h.w4) (by decide))
  have u13 := u12.sub ((((((((h.p14)).mul (h.v2) (by decide)).mul (h.v3) (by decide)).mul (h.w2) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two)
  have u14 := u13.sub (((((((h.p14)).mul (h.v2) (by decide)).mul (h.w2) (by decide)).mul (h.w3) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u15 := u14.sub (((((((h.p14)).mul (h.v3) (by decide)).mul (h.w2) (by decide)).mul (h.w2) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u16 := u15.add ((((((((h.p14)).mul (h.v3) (by decide)).mul (h.w4) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u17 := u16.add ((((h.p14)).mul (h.v5) (by decide)).mul (h.w2) (by decide))
  have u18 := u17.add ((((((h.p14)).mul (h.w3) (by decide)).mul (h.w4) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u19 := u18.add ((((((((h.p15)).mul (h.v2) (by decide)).mul (h.w4) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u20 := u19.add ((((((h.p15)).mul (h.w2) (by decide)).mul (h.w4) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u21 := u20.sub (((((((h.p16)).mul (h.v2) (by decide)).mul (h.v3) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two)
  have u22 := u21.add (((((((h.p16)).mul (h.v2) (by decide)).mul (h.w3) (by decide)).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u23 := u22.add (((((((h.p16)).mul (h.v3) (by decide)).mul (h.w2) (by decide)).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u24 := u23.add (((h.p16)).mul (h.v5) (by decide))
  have u25 := u24.add (((((h.p16)).mul (h.w2) (by decide)).mul (h.w3) (by decide)).div_const 2 h.two)
  have u26 := u25.add ((((((((h.p17)).mul (h.v2) (by decide)).mul (h.w2) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u27 := u26.add ((((((h.p17)).mul (h.w2) (by decide)).mul (h.w2) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u28 := u27.sub (((h.p17)).mul (h.w4) (by decide))
  have u29 := u28.add (((((((k.p18 l h)).mul (h.v3) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u30 := u29.sub ((((((k.p18 l h)).mul (h.w3) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two)
  have u31 := u30.add (((((((k.p19 l h)).mul (h.v2) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u32 := u31.sub ((((((k.p19 l h)).mul (h.w2) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two)
  have u33 := u32.sub ((((((((h.p9)).mul (h.t10) (by decide)).mul (h.v2) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u34 := u33.sub ((((((h.p9)).mul (h.t10) (by decide)).mul (h.w2) (by decide)).div_const 2 h.two).div_const 2 h.two)
  apply u34.transport
  · unfold termT3
    ring
  ring

#print axioms viewT3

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
theorem viewU3 (k : Tail T V P Q) (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 19 (termU3 T V W P) (1/8*x.y 29*x.d*x.f^2) := by
  have u0 := (((((((h.p14)).mul (h.v2) (by decide)).mul (h.v3) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).neg
  have u1 := u0.sub ((((((h.p14)).mul (h.v2) (by decide)).mul (h.w3) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u2 := u1.sub ((((((h.p14)).mul (h.v3) (by decide)).mul (h.w2) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u3 := u2.add (((h.p14)).mul (h.v5) (by decide))
  have u4 := u3.add (((((((h.p16)).mul (h.v3) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u5 := u4.add (((((h.p16)).mul (h.w3) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u6 := u5.add (((((((h.p17)).mul (h.v2) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two)
  have u7 := u6.add (((((h.p17)).mul (h.w2) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u8 := u7.sub ((k.p19 l h))
  have u9 := u8.add (((h.p9)).mul (h.t10) (by decide))
  apply u9.transport
  · unfold termU3
    ring
  ring

#print axioms viewU3

theorem viewV3 (k : Tail T V P Q) (l : Relation Y T Q O) (h : Inputs v F C x Y T V W P L) :
    Trace v F C 18 (termV3 V W P) (14/3*x.d^3*x.f+1/27*x.f^3) := by
  have u0 := ((((((h.p16)).mul (h.v2) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two
  have u1 := u0.add (((((h.p16)).mul (h.w2) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u2 := u1.sub ((k.p18 l h))
  apply u2.transport
  · unfold termV3
    ring
  ring

#print axioms viewV3

theorem viewR3 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 10 (termR3 V W L) (- 6*x.d*x.f) := by
  have u0 := (((h.l10)).mul_const 2 h.two).neg
  have u1 := u0.add ((((((h.l8)).mul (h.v2) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two)
  have u2 := u1.add ((((h.l8)).mul (h.w2) (by decide)).div_const 2 h.two)
  apply u2.transport
  · unfold termR3
    ring
  ring

#print axioms viewR3

theorem viewZ3 (h : Inputs v F C x Y T V W P L) :
    Trace v F C 8 (termZ3 V W) (3*x.d^2) := by
  have u0 := (((((((h.v2)).mul (h.v6) (by decide)).mul_const 3 h.three).div_const 2 h.two).div_const 2 h.two).div_const 2 h.two).neg
  have u1 := u0.sub (((((h.v6)).mul (h.w2) (by decide)).div_const 2 h.two).div_const 2 h.two)
  have u2 := u1.add ((h.v8))
  apply u2.transport
  · unfold termZ3
    ring
  ring

#print axioms viewZ3

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
