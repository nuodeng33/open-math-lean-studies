import SecondPoleLinkPeakExtraMeasure

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockc10 (x : Raw K) :=
  x.a*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(271/64)
    +x.a*1*1*x.y 30*x.y 26*x.z*x.z*(9/8)
    +x.a*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(615/128)
    +x.a*x.a*1*x.y 26*x.z*(3/2)
    +x.a*x.a*x.d*x.y 30*x.z*(75/2)
    +x.a*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(75/16)
    +x.a*(x.a^2)*(x.a^2)*(6)
    +x.a*(x.a^2)*x.d*(100)
    +x.a*x.d*1*x.y 28*(45)
    -x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(1145/2048)
    -x.a*1*1*x.y 28*x.y 28*(8)
    -x.a*1*1*x.y 24
    -x.a*x.a*1*x.y 30*x.y 28*x.z*(123/8)
    -x.a*(x.a^2)*1*x.y 28*(35)
    -x.a*(x.a^2)*x.a*x.y 30*x.z*(125/4)
    -x.a*(x.a*x.f)*(15)
    -x.a*x.d*1*x.y 30*x.y 30*x.z*x.z*(225/16)

theorem Bounds.blockc10 (h : Bounds v μ A B x) :
    Decays v μ 2 A (blockc10 x) := by
  obtain ⟨c0,_,_⟩ := h.primary
  obtain ⟨s0,s1,s2,s3,_,s5,_⟩ := h.small
  have w0 := ((c0).extend h.posA s0).extend s0
  have w1 := ((c0).extend h.posA s1).extend s0
  have w2 := ((c0).extend h.posA s1).extend s3
  have w3 := ((c0).extend h.posA s2).extend s0
  have w4 := ((c0).extend h.posA s2).extend s1
  have w5 := ((c0).extend h.posA s2).extend s2
  have w6 := ((c0).extend h.posA s2).extend s3
  have w7 := (c0).extend h.posA s5
  have w8 := ((c0).extend h.posA s3).extend s0
  have r0 : v (1145/2048:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1145 2048 (by decide) (by decide)
  have r1 : v (271/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 271 64 (by decide) (by decide)
  have r2 : v (9/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 8 (by decide) (by decide)
  have r3 : v (8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 8 (by decide)).le
  have r4 : v (615/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 615 128 (by decide) (by decide)
  have r5 : v (123/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 123 8 (by decide) (by decide)
  have r6 : v (3/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have r7 : v (75/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 75 2 (by decide) (by decide)
  have r8 : v (75/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 75 16 (by decide) (by decide)
  have r9 : v (35:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 35 (by decide)).le
  have r10 : v (125/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 125 4 (by decide) (by decide)
  have r11 : v (6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have r12 : v (100:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 100 (by decide)).le
  have r13 : v (15:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 15 (by decide)).le
  have r14 : v (225/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have r15 : v (45:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 45 (by decide)).le
  exact ((((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r1).add
    ((((((w0).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r2)).add
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r4)).add
    ((((w1).right (h.label 26)).right h.z.le).right r6)).add
    ((((w2).right (h.label 30)).right h.z.le).right r7)).add
    ((((((w3).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r8)).add
    ((w5).right r11)).add
    ((w6).right r12)).add
    (((w8).right (h.label 28)).right r15)).sub
    ((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r0)).sub
    ((((w0).right (h.label 28)).right (h.label 28)).right r3)).sub
    ((w0).right (h.label 24))).sub
    (((((w1).right (h.label 30)).right (h.label 28)).right h.z.le).right r5)).sub
    (((w3).right (h.label 28)).right r9)).sub
    ((((w4).right (h.label 30)).right h.z.le).right r10)).sub
    ((w7).right r13)).sub
    ((((((w8).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r14)

#print axioms blockc10
#print axioms Bounds.blockc10

def blockc11 (x : Raw K) :=
  x.f*1*x.y 30*x.y 30*x.z*x.z*(41/64)
    +x.f*x.d*(5)
    +x.z*1*x.y 22*(1/2)
    +x.z*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(399/16384)
    +x.z*1*x.y 30*x.y 30*x.y 26*x.z*x.z*(27/128)
    +x.z*x.d*x.y 30*x.y 28*(7/8)
    -x.a*x.d*x.d*(60)
    -x.a*x.f*x.y 30*x.z*(5/4)
    -x.f*1*x.y 28*(2)
    -x.z*1*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*(49/512)
    -x.z*1*x.y 30*x.y 24*(3/8)
    -x.z*x.d*x.y 30*x.y 30*x.y 30*x.z*x.z*(35/128)
    -x.z*x.d*x.y 26

theorem Bounds.blockc11 (h : Bounds v μ A B x) :
    Decays v μ 2 A (blockc11 x) := by
  obtain ⟨c0,c1,c2⟩ := h.primary
  obtain ⟨s0,_,_,s3,s4,_,_⟩ := h.small
  have w0 := ((c0).extend h.posA s3).extend s3
  have w1 := (c0).extend h.posA s4
  have w2 := (c1).extend h.posA s0
  have w3 := (c1).extend h.posA s3
  have w4 := (c2).extend s0
  have w5 := (c2).extend s3
  have r0 : v (60:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 60 (by decide)).le
  have r1 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r2 : v (41/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 41 64 (by decide) (by decide)
  have r3 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r4 : v (5:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 5 (by decide)).le
  have r5 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r6 : v (399/16384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 399 16384 (by decide) (by decide)
  have r7 : v (49/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 512 (by decide) (by decide)
  have r8 : v (27/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 128 (by decide) (by decide)
  have r9 : v (3/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  have r10 : v (35/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 128 (by decide) (by decide)
  have r11 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  exact (((((((((((((((((w2).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r2).add
    ((w3).right r4)).add
    (((w4).right (h.label 22)).right r5)).add
    (((((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r6)).add
    (((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r8)).add
    ((((w5).right (h.label 30)).right (h.label 28)).right r11)).sub
    ((w0).right r0)).sub
    ((((w1).right (h.label 30)).right h.z.le).right r1)).sub
    (((w2).right (h.label 28)).right r3)).sub
    ((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r7)).sub
    ((((w4).right (h.label 30)).right (h.label 24)).right r9)).sub
    (((((((w5).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r10)).sub
    ((w5).right (h.label 26))

#print axioms blockc11
#print axioms Bounds.blockc11

section
variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_c1 (k : Source x Y T V W P L) :
    c1 V W L=
      blockc10 x+blockc11 x := by
  unfold c1
  rw [k.solveL10,k.l6,k.solveL8,k.solveV2,k.solveV4,k.solveW2]
  unfold blockc10 blockc11
  ring

theorem Bounds.decays_c1 (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 2 A (c1 V W L) := by
  rw [k.equation_c1]
  exact (h.blockc10).add h.blockc11

#print axioms Source.equation_c1
#print axioms Bounds.decays_c1
end

def blockc20 (x : Raw K) :=
  x.a*1*x.y 28*(15)
    +x.a*x.a*x.y 30*x.z*(25/2)
    +x.a*(x.a^2)*(100/3)
    +x.z*x.y 30*x.y 28*(7/24)
    -x.a*1*x.y 30*x.y 30*x.z*x.z*(75/16)
    -x.a*x.d*(40)
    -x.z*x.y 30*x.y 30*x.y 30*x.z*x.z*(35/384)
    -x.z*x.y 26*(1/3)

theorem Bounds.blockc20 (h : Bounds v μ A B x) :
    Decays v μ 1 A (blockc20 x) := by
  obtain ⟨c0,_,c2⟩ := h.primary
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (c0).extend h.posA s0
  have w1 := (c0).extend h.posA s1
  have w2 := (c0).extend h.posA s2
  have w3 := (c0).extend h.posA s3
  have w4 := c2
  have r0 : v (75/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 75 16 (by decide) (by decide)
  have r1 : v (15:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 15 (by decide)).le
  have r2 : v (25/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 2 (by decide) (by decide)
  have r3 : v (100/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 100 3 (by decide) (by decide)
  have r4 : v (40:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 40 (by decide)).le
  have r5 : v (35/384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 384 (by decide) (by decide)
  have r6 : v (7/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  have r7 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  exact (((((((((w0).right (h.label 28)).right r1).add
    ((((w1).right (h.label 30)).right h.z.le).right r2)).add
    ((w2).right r3)).add
    ((((w4).right (h.label 30)).right (h.label 28)).right r6)).sub
    ((((((w0).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r0)).sub
    ((w3).right r4)).sub
    (((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r5)).sub
    (((w4).right (h.label 26)).right r7)

#print axioms blockc20
#print axioms Bounds.blockc20

section
variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_c2 (k : Source x Y T V W P L) :
    c2 V W L-5*x.f/3=
      blockc20 x := by
  unfold c2
  rw [k.l6,k.solveV2,k.solveV4,k.solveV6,k.solveW2,k.solveW4]
  unfold blockc20
  ring

theorem Bounds.decays_c2 (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 1 A (c2 V W L-5*x.f/3) := by
  rw [k.equation_c2]
  exact h.blockc20

#print axioms Source.equation_c2
#print axioms Bounds.decays_c2
end

def blockd20 (x : Raw K) :=
  (x.a*x.z)*x.y 27*(7/3)
    +x.b*1*x.y 28*(15)
    +x.b*x.a*x.y 30*x.z*(5)
    +x.b*(x.a^2)*(260)
    +x.z*x.y 30*x.y 27*x.z*(5/24)
    -(x.a*x.z)*x.y 30*x.y 29*(49/24)
    -x.b*1*x.y 30*x.y 30*x.z*x.z*(75/16)
    -x.b*x.d*(40)
    -x.z*x.y 30*x.y 30*x.y 29*x.z*(77/384)

theorem Bounds.blockd20 (h : Bounds v μ A B x) :
    Decays v μ 1 B (blockd20 x) := by
  obtain ⟨d0,_,_,_,d4,d5,_,_,_⟩ := h.secondary
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := d4
  have w1 := (d0).extend h.posB s0
  have w2 := (d0).extend h.posB s1
  have w3 := (d0).extend h.posB s2
  have w4 := (d0).extend h.posB s3
  have w5 := d5
  have r0 : v (49/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 24 (by decide) (by decide)
  have r1 : v (7/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 3 (by decide) (by decide)
  have r2 : v (75/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 75 16 (by decide) (by decide)
  have r3 : v (15:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 15 (by decide)).le
  have r4 : v (5:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 5 (by decide)).le
  have r5 : v (260:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 260 (by decide)).le
  have r6 : v (40:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 40 (by decide)).le
  have r7 : v (77/384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 77 384 (by decide) (by decide)
  have r8 : v (5/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 24 (by decide) (by decide)
  exact ((((((((((w0).right (h.label 27)).right r1).add
    (((w1).right (h.label 28)).right r3)).add
    ((((w2).right (h.label 30)).right h.z.le).right r4)).add
    ((w3).right r5)).add
    (((((w5).right (h.label 30)).right (h.label 27)).right h.z.le).right r8)).sub
    ((((w0).right (h.label 30)).right (h.label 29)).right r0)).sub
    ((((((w1).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r2)).sub
    ((w4).right r6)).sub
    ((((((w5).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r7)

#print axioms blockd20
#print axioms Bounds.blockd20

section
variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_d2 (k : Source x Y T V W P L) :
    d2 V W L-(5*x.g/3-20*(-x.y 29/8)*x.a^2-(x.y 25-7*x.y 29*x.y 28/8)/3)=
      blockd20 x := by
  unfold d2
  rw [k.l7,k.solveV2,k.solveV3,k.solveV4,k.solveV5,k.solveV7,k.solveW2,k.solveW3,k.solveW4]
  unfold blockd20
  ring

theorem Bounds.decays_d2 (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 1 B (d2 V W L-(5*x.g/3-20*(-x.y 29/8)*x.a^2-(x.y 25-7*x.y 29*x.y 28/8)/3)) := by
  rw [k.equation_d2]
  exact h.blockd20

#print axioms Source.equation_d2
#print axioms Bounds.decays_d2
end

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
