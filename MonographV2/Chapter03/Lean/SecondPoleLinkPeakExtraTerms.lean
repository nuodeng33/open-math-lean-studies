import SecondPoleLinkPeakExtraBounds

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K : Type} [Field K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Input K}

def part2 (x : Input K) :=
  x.z*x.d*x.a^2*x.y 27*(3)
    +x.z*x.d*x.d*x.y 30*x.y 29*(7/8)
    +x.a*x.b*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(271/32)
    +x.a*x.b*1*1*x.y 30*x.y 26*x.z*x.z*(9/4)
    +x.a*x.b*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(615/64)
    +x.a*x.b*x.a*1*x.y 26*x.z*(3)
    +x.a*x.b*x.a^2*1*x.y 30*x.y 30*x.z*x.z*(75/8)
    +x.a*x.b*x.a^2*x.a^2*(12)
    +x.a*x.b*x.d*1*x.y 28*(90)
    -x.z*x.d*x.d*x.y 27
    -x.a*x.b*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(1145/1024)
    -x.a*x.b*1*1*x.y 28*x.y 28*(16)
    -x.a*x.b*1*1*x.y 24*(2)
    -x.a*x.b*x.a*1*x.y 30*x.y 28*x.z*(123/4)
    -x.a*x.b*x.a^2*1*x.y 28*(70)
    -x.a*x.b*x.a^2*x.a*x.y 30*x.z*(125/2)
    -x.a*x.b*x.d*1*x.y 30*x.y 30*x.z*x.z*(225/8)

theorem Bounds.part2 (h : Bounds v μ A B x) :
    Minor v μ (A*B) (part2 x) := by
  obtain ⟨s1,_,_,_,s5,s6,s7,s8⟩ := h.seeds
  have f0 := Minor.pair h.pos h.pair s8 s7
  have f1 := Minor.pair h.pos h.pair s8 s8
  have f2 := Minor.pair h.pos s1 s5 s5
  have f3 := Minor.pair h.pos s1 s6 s5
  have f4 := Minor.pair h.pos s1 s7 s5
  have f5 := Minor.pair h.pos s1 s7 s6
  have f6 := Minor.pair h.pos s1 s7 s7
  have f7 := Minor.pair h.pos s1 s8 s5
  have c0 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have c1 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have c2 : v (1145/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1145 1024 (by decide) (by decide)
  have c3 : v (271/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 271 32 (by decide) (by decide)
  have c4 : v (9/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 4 (by decide) (by decide)
  have c5 : v (16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 16 (by decide)).le
  have c6 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have c7 : v (615/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 615 64 (by decide) (by decide)
  have c8 : v (123/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 123 4 (by decide) (by decide)
  have c9 : v (75/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 75 8 (by decide) (by decide)
  have c10 : v (70:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 70 (by decide)).le
  have c11 : v (125/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 125 2 (by decide) (by decide)
  have c12 : v (12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 12 (by decide)).le
  have c13 : v (225/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 225 8 (by decide) (by decide)
  have c14 : v (90:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 90 (by decide)).le
  exact ((((((((((((((((((f0).right (h.label 27)).right c0).add
    ((((f1).right (h.label 30)).right (h.label 29)).right c1)).add
    (((((((f2).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.l)).right (h.l)).right c3)).add
    ((((((f2).right (h.label 30)).right (h.label 26)).right (h.l)).right (h.l)).right c4)).add
    ((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right (h.l)).right c7)).add
    ((((f3).right (h.label 26)).right (h.l)).right c0)).add
    ((((((f4).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right c9)).add
    ((f6).right c12)).add
    (((f7).right (h.label 28)).right c14)).sub
    ((f1).right (h.label 27))).sub
    ((((((((((f2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c2)).sub
    ((((f2).right (h.label 28)).right (h.label 28)).right c5)).sub
    (((f2).right (h.label 24)).right c6)).sub
    (((((f3).right (h.label 30)).right (h.label 28)).right (h.l)).right c8)).sub
    (((f4).right (h.label 28)).right c10)).sub
    ((((f5).right (h.label 30)).right (h.l)).right c11)).sub
    ((((((f7).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right c13)

#print axioms part2
#print axioms Bounds.part2

def part3 (x : Input K) :=
  x.a*x.b*x.d*x.a*x.y 30*x.z*(75)
    +x.a*x.b*x.d*x.a^2*(200)
    +x.a*1*x.y 21
    +x.a*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*(11081/24576)
    +x.a*1*x.y 30*x.y 30*x.y 25*x.z*x.z*(39/64)
    +x.a*1*x.y 30*x.y 29*x.y 26*x.z*x.z*(137/96)
    +x.a*1*x.y 30*x.y 28*x.y 27*x.z*x.z*(7/12)
    +x.a*x.d*x.y 30*x.y 27*x.z*x.z*(9/4)
    +x.a*x.d*x.y 29*x.y 28*(7/4)
    -x.a*x.b*x.d*x.d*(120)
    -x.a*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*(23/48)
    -x.a*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*(833/768)
    -x.a*1*x.y 30*x.y 23*x.z*x.z
    -x.a*1*x.y 29*x.y 24*(3/4)
    -x.a*1*x.y 27*x.y 26*x.z*x.z*(2/3)
    -x.a*x.d*x.y 30*x.y 30*x.y 29*x.z*x.z*(133/64)
    -x.a*x.d*x.y 25*(2)

theorem Bounds.part3 (h : Bounds v μ A B x) :
    Minor v μ (A*B) (part3 x) := by
  obtain ⟨s1,s2,_,_,s5,s6,s7,s8⟩ := h.seeds
  have f0 := Minor.pair h.pos s1 s8 s6
  have f1 := Minor.pair h.pos s1 s8 s7
  have f2 := Minor.pair h.pos s1 s8 s8
  have f3 := Minor.single h.pos s2 s5
  have f4 := Minor.single h.pos s2 s8
  have c0 : v (75:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 75 (by decide)).le
  have c1 : v (200:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 200 (by decide)).le
  have c2 : v (120:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 120 (by decide)).le
  have c3 : v (11081/24576:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11081 24576 (by decide) (by decide)
  have c4 : v (23/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 48 (by decide) (by decide)
  have c5 : v (833/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 833 768 (by decide) (by decide)
  have c6 : v (39/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 39 64 (by decide) (by decide)
  have c7 : v (137/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 137 96 (by decide) (by decide)
  have c8 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have c9 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have c10 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have c11 : v (133/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 133 64 (by decide) (by decide)
  have c12 : v (9/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 4 (by decide) (by decide)
  have c13 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have c14 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  exact (((((((((((((((((((f0).right (h.label 30)).right (h.l)).right c0).add
    ((f1).right c1)).add
    ((f3).right (h.label 21))).add
    (((((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c3)).add
    (((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 25)).right (h.l)).right (h.l)).right c6)).add
    (((((((f3).right (h.label 30)).right (h.label 29)).right (h.label 26)).right (h.l)).right (h.l)).right c7)).add
    (((((((f3).right (h.label 30)).right (h.label 28)).right (h.label 27)).right (h.l)).right (h.l)).right c8)).add
    ((((((f4).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right c12)).add
    ((((f4).right (h.label 29)).right (h.label 28)).right c13)).sub
    ((f2).right c2)).sub
    ((((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c4)).sub
    ((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.l)).right (h.l)).right c5)).sub
    (((((f3).right (h.label 30)).right (h.label 23)).right (h.l)).right (h.l))).sub
    ((((f3).right (h.label 29)).right (h.label 24)).right c9)).sub
    ((((((f3).right (h.label 27)).right (h.label 26)).right (h.l)).right (h.l)).right c10)).sub
    (((((((f4).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right c11)).sub
    (((f4).right (h.label 25)).right c14)

#print axioms part3
#print axioms Bounds.part3

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Window

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K : Type} [Field K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Input K}

def part4 (x : Input K) :=
  x.a^3*1*x.y 30*x.y 30*x.y 29*x.z*x.z*(221/192)
    +x.a^3*x.d*x.y 29*(5)
    +x.z*x.b*1*x.y 22
    +x.z*x.b*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(399/8192)
    +x.z*x.b*1*x.y 30*x.y 30*x.y 26*x.z*x.z*(27/64)
    +x.z*x.b*x.d*x.y 30*x.y 28*(7/4)
    -x.a^3*1*x.y 30*x.y 27*x.z*x.z*(2/3)
    -x.a^3*1*x.y 29*x.y 28*(19/12)
    -x.a^3*1*x.y 25*(1/3)
    -x.a^3*x.a^2*x.y 29*(1/2)
    -x.z*x.b*1*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*(49/256)
    -x.z*x.b*1*x.y 30*x.y 24*(3/4)
    -x.z*x.b*x.d*x.y 30*x.y 30*x.y 30*x.z*x.z*(35/64)
    -x.z*x.b*x.d*x.y 26*(2)

theorem Bounds.part4 (h : Bounds v μ A B x) :
    Minor v μ (A*B) (part4 x) := by
  obtain ⟨_,_,s3,s4,s5,_,s7,s8⟩ := h.seeds
  have f0 := Minor.single h.pos s3 s5
  have f1 := Minor.single h.pos s3 s7
  have f2 := Minor.single h.pos s3 s8
  have f3 := Minor.single h.pos s4 s5
  have f4 := Minor.single h.pos s4 s8
  have c0 : v (221/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 221 192 (by decide) (by decide)
  have c1 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have c2 : v (19/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 12 (by decide) (by decide)
  have c3 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have c4 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have c5 : v (5:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 5 (by decide)).le
  have c6 : v (399/8192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 399 8192 (by decide) (by decide)
  have c7 : v (49/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 256 (by decide) (by decide)
  have c8 : v (27/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 64 (by decide) (by decide)
  have c9 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have c10 : v (35/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 64 (by decide) (by decide)
  have c11 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have c12 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  exact (((((((((((((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right c0).add
    (((f2).right (h.label 29)).right c5)).add
    ((f3).right (h.label 22))).add
    (((((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c6)).add
    (((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 26)).right (h.l)).right (h.l)).right c8)).add
    ((((f4).right (h.label 30)).right (h.label 28)).right c11)).sub
    ((((((f0).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right c1)).sub
    ((((f0).right (h.label 29)).right (h.label 28)).right c2)).sub
    (((f0).right (h.label 25)).right c3)).sub
    (((f1).right (h.label 29)).right c4)).sub
    ((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.l)).right (h.l)).right c7)).sub
    ((((f3).right (h.label 30)).right (h.label 24)).right c9)).sub
    (((((((f4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right c10)).sub
    (((f4).right (h.label 26)).right c12)

#print axioms part4
#print axioms Bounds.part4

theorem residual_sum [CharZero K] (x : Input K) : Source.reduced x=part0 x+part1 x+part2 x+part3 x+part4 x := by
  unfold Source.reduced part0 part1 part2 part3 part4
  ring

theorem Bounds.minor [CharZero K] (h : Bounds v μ A B x) :
    Minor v μ (A*B) (Source.reduced x) := by
  rw [residual_sum]
  exact ((((h.part0).add h.part1).add h.part2).add h.part3).add h.part4

#print axioms residual_sum
#print axioms Bounds.minor

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
