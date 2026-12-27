import SecondPoleLinkPeakExtraMeasure
import SecondPoleLinkPeakExtraShape

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockd10 (x : Raw K) :=
  1*1*x.y 21*(1/2)
    +1*x.d*x.y 29*x.y 28*(7/8)
    +(x.a^2)*1*x.y 25*(7/2)
    +(x.a^2)*x.d*x.y 29*(15/2)
    +(x.a*x.z)*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(315/512)
    +(x.a*x.z)*1*x.y 30*x.y 25*(13/8)
    +(x.a*x.z)*1*x.y 29*x.y 26*(13/8)
    +(x.a*x.z)*x.a*x.y 30*x.y 30*x.y 29*x.z*(669/128)
    -1*1*x.y 29*x.y 24*(3/8)
    -1*x.d*x.y 25
    -(x.a^2)*1*x.y 29*x.y 28*(47/8)
    -(x.a^2)*(x.a^2)*x.y 29*(45/4)
    -(x.a*x.e)*(5/2)
    -(x.a*x.z)*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(19/32)
    -(x.a*x.z)*1*x.y 30*x.y 29*x.y 28*(21/32)
    -(x.a*x.z)*1*x.y 28*x.y 27
    -(x.a*x.z)*1*x.y 23*(2)

theorem Bounds.blockd10 (h : Bounds v μ A B x) :
    Decays v μ 2 B (blockd10 x) := by
  obtain ⟨_,_,d2,d3,d4,_,_,d7,_⟩ := h.secondary
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (d3).extend h.posB s0
  have w1 := (d3).extend h.posB s3
  have w2 := (d2).extend h.posB s0
  have w3 := (d2).extend h.posB s2
  have w4 := (d2).extend h.posB s3
  have w5 := d7
  have w6 := (d4).extend s0
  have w7 := (d4).extend s1
  have r0 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r1 : v (3/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  have r2 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have r3 : v (47/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 47 8 (by decide) (by decide)
  have r4 : v (7/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 2 (by decide) (by decide)
  have r5 : v (45/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 45 4 (by decide) (by decide)
  have r6 : v (15/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 2 (by decide) (by decide)
  have r7 : v (5/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 2 (by decide) (by decide)
  have r8 : v (315/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 315 512 (by decide) (by decide)
  have r9 : v (19/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 32 (by decide) (by decide)
  have r10 : v (21/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have r11 : v (13/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13 8 (by decide) (by decide)
  have r12 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r13 : v (669/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 669 128 (by decide) (by decide)
  exact ((((((((((((((((((w0).right (h.label 21)).right r0).add
    ((((w1).right (h.label 29)).right (h.label 28)).right r2)).add
    (((w2).right (h.label 25)).right r4)).add
    (((w4).right (h.label 29)).right r6)).add
    ((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r8)).add
    ((((w6).right (h.label 30)).right (h.label 25)).right r11)).add
    ((((w6).right (h.label 29)).right (h.label 26)).right r11)).add
    ((((((w7).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r13)).sub
    ((((w0).right (h.label 29)).right (h.label 24)).right r1)).sub
    ((w1).right (h.label 25))).sub
    ((((w2).right (h.label 29)).right (h.label 28)).right r3)).sub
    (((w3).right (h.label 29)).right r5)).sub
    ((w5).right r7)).sub
    (((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r9)).sub
    (((((w6).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r10)).sub
    (((w6).right (h.label 28)).right (h.label 27))).sub
    (((w6).right (h.label 23)).right r12)

#print axioms blockd10
#print axioms Bounds.blockd10

def blockd11 (x : Raw K) :=
  (x.a*x.z)*(x.a^2)*x.y 30*x.y 29*(53/24)
    +(x.a*x.z)*x.d*x.y 27*(7)
    +x.b*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(299/64)
    +x.b*1*1*x.y 30*x.y 26*x.z*x.z*(5/8)
    +x.b*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(235/64)
    +x.b*x.a*1*x.y 26*x.z*(7)
    +x.b*x.a*x.d*x.y 30*x.z*(15)
    +x.b*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(1425/16)
    -(x.a*x.z)*x.a*x.y 30*x.y 27*x.z*(19/4)
    -(x.a*x.z)*(x.a^2)*x.y 27*(14/3)
    -(x.a*x.z)*x.d*x.y 30*x.y 29*(49/8)
    -x.b*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(1425/2048)
    -x.b*1*1*x.y 28*x.y 28*(8)
    -x.b*1*1*x.y 24
    -x.b*x.a*1*x.y 30*x.y 28*x.z*(47/4)
    -x.b*(x.a^2)*1*x.y 28*(285)
    -x.b*(x.a^2)*x.a*x.y 30*x.z*(225)

theorem Bounds.blockd11 (h : Bounds v μ A B x) :
    Decays v μ 2 B (blockd11 x) := by
  obtain ⟨d0,_,_,_,d4,_,_,_,_⟩ := h.secondary
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (d4).extend s1
  have w1 := (d4).extend s2
  have w2 := (d4).extend s3
  have w3 := ((d0).extend h.posB s0).extend s0
  have w4 := ((d0).extend h.posB s1).extend s0
  have w5 := ((d0).extend h.posB s1).extend s3
  have w6 := ((d0).extend h.posB s2).extend s0
  have w7 := ((d0).extend h.posB s2).extend s1
  have r0 : v (19/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 4 (by decide) (by decide)
  have r1 : v (53/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 53 24 (by decide) (by decide)
  have r2 : v (14/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 14 3 (by decide) (by decide)
  have r3 : v (49/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 8 (by decide) (by decide)
  have r4 : v (7:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 7 (by decide)).le
  have r5 : v (1425/2048:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1425 2048 (by decide) (by decide)
  have r6 : v (299/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 299 64 (by decide) (by decide)
  have r7 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have r8 : v (8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 8 (by decide)).le
  have r9 : v (235/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 235 64 (by decide) (by decide)
  have r10 : v (47/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 47 4 (by decide) (by decide)
  have r11 : v (15:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 15 (by decide)).le
  have r12 : v (1425/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1425 16 (by decide) (by decide)
  have r13 : v (285:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 285 (by decide)).le
  have r14 : v (225:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 225 (by decide)).le
  exact (((((((((((((((((((w1).right (h.label 30)).right (h.label 29)).right r1).add
    (((w2).right (h.label 27)).right r4)).add
    (((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r6)).add
    ((((((w3).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r7)).add
    ((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r9)).add
    ((((w4).right (h.label 26)).right h.z.le).right r4)).add
    ((((w5).right (h.label 30)).right h.z.le).right r11)).add
    ((((((w6).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r12)).sub
    (((((w0).right (h.label 30)).right (h.label 27)).right h.z.le).right r0)).sub
    (((w1).right (h.label 27)).right r2)).sub
    ((((w2).right (h.label 30)).right (h.label 29)).right r3)).sub
    ((((((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r5)).sub
    ((((w3).right (h.label 28)).right (h.label 28)).right r8)).sub
    ((w3).right (h.label 24))).sub
    (((((w4).right (h.label 30)).right (h.label 28)).right h.z.le).right r10)).sub
    (((w6).right (h.label 28)).right r13)).sub
    ((((w7).right (h.label 30)).right h.z.le).right r14)

#print axioms blockd11
#print axioms Bounds.blockd11

def blockd12 (x : Raw K) :=
  x.b*(x.a^2)*x.d*(780)
    +x.b*x.d*1*x.y 28*(45)
    +x.e*x.y 30*x.z*(1/16)
    +(x.f*x.z)*x.y 30*x.y 29*(7/24)
    +x.g*1*x.y 30*x.y 30*x.z*x.z*(41/64)
    +x.g*x.d*(5)
    +x.z*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*(6209/49152)
    -x.b*(x.a^2)*(x.a^2)*(370)
    -x.b*(x.a*x.f)*(40)
    -x.b*x.d*1*x.y 30*x.y 30*x.z*x.z*(225/16)
    -x.b*x.d*x.d*(60)
    -(x.f*x.z)*x.y 27*(1/3)
    -x.g*1*x.y 28*(2)
    -x.g*x.a*x.y 30*x.z*(5/4)
    -x.g*(x.a^2)*(15)
    -x.z*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*(103/768)
    -x.z*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*(581/1536)

theorem Bounds.blockd12 (h : Bounds v μ A B x) :
    Decays v μ 2 B (blockd12 x) := by
  obtain ⟨d0,d1,_,_,_,d5,d6,_,d8⟩ := h.secondary
  obtain ⟨s0,s1,s2,s3,_,s5,_⟩ := h.small
  have w0 := ((d0).extend h.posB s2).extend s2
  have w1 := ((d0).extend h.posB s2).extend s3
  have w2 := (d0).extend h.posB s5
  have w3 := ((d0).extend h.posB s3).extend s0
  have w4 := ((d0).extend h.posB s3).extend s3
  have w5 := d8
  have w6 := d6
  have w7 := (d1).extend h.posB s0
  have w8 := (d1).extend h.posB s1
  have w9 := (d1).extend h.posB s2
  have w10 := (d1).extend h.posB s3
  have w11 := (d5).extend s0
  have r0 : v (370:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 370 (by decide)).le
  have r1 : v (780:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 780 (by decide)).le
  have r2 : v (40:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 40 (by decide)).le
  have r3 : v (225/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have r4 : v (45:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 45 (by decide)).le
  have r5 : v (60:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 60 (by decide)).le
  have r6 : v (1/16:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 16 (by decide) (by decide)
  have r7 : v (7/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  have r8 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r9 : v (41/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 41 64 (by decide) (by decide)
  have r10 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r11 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r12 : v (15:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 15 (by decide)).le
  have r13 : v (5:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 5 (by decide)).le
  have r14 : v (6209/49152:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 6209 49152 (by decide) (by decide)
  have r15 : v (103/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 103 768 (by decide) (by decide)
  have r16 : v (581/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 581 1536 (by decide) (by decide)
  exact (((((((((((((((((w1).right r1).add
    (((w3).right (h.label 28)).right r4)).add
    ((((w5).right (h.label 30)).right h.z.le).right r6)).add
    ((((w6).right (h.label 30)).right (h.label 29)).right r7)).add
    ((((((w7).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r9)).add
    ((w10).right r13)).add
    ((((((((((w11).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right r14)).sub
    ((w0).right r0)).sub
    ((w2).right r2)).sub
    ((((((w3).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r3)).sub
    ((w4).right r5)).sub
    (((w6).right (h.label 27)).right r8)).sub
    (((w7).right (h.label 28)).right r10)).sub
    ((((w8).right (h.label 30)).right h.z.le).right r11)).sub
    ((w9).right r12)).sub
    (((((((((w11).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r15)).sub
    (((((((w11).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right r16)

#print axioms blockd12
#print axioms Bounds.blockd12

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockd13 (x : Raw K) :=
  x.z*1*x.y 30*x.y 30*x.y 25*x.z*(15/128)
    +x.z*1*x.y 30*x.y 29*x.y 26*x.z*(101/192)
    +x.z*1*x.y 30*x.y 28*x.y 27*x.z*(7/24)
    +x.z*x.d*x.y 30*x.y 27*x.z*(5/8)
    -x.z*1*x.y 30*x.y 23*x.z*(1/4)
    -x.z*1*x.y 27*x.y 26*x.z*(1/3)
    -x.z*x.d*x.y 30*x.y 30*x.y 29*x.z*(77/128)

theorem Bounds.blockd13 (h : Bounds v μ A B x) :
    Decays v μ 2 B (blockd13 x) := by
  obtain ⟨_,_,_,_,_,d5,_,_,_⟩ := h.secondary
  obtain ⟨s0,_,_,s3,_,_,_⟩ := h.small
  have w0 := (d5).extend s0
  have w1 := (d5).extend s3
  have r0 : v (15/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 128 (by decide) (by decide)
  have r1 : v (101/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 101 192 (by decide) (by decide)
  have r2 : v (7/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  have r3 : v (1/4:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 4 (by decide) (by decide)
  have r4 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r5 : v (77/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 77 128 (by decide) (by decide)
  have r6 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  exact (((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right r0).add
    ((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right r1)).add
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right r2)).add
    (((((w1).right (h.label 30)).right (h.label 27)).right h.z.le).right r6)).sub
    (((((w0).right (h.label 30)).right (h.label 23)).right h.z.le).right r3)).sub
    (((((w0).right (h.label 27)).right (h.label 26)).right h.z.le).right r4)).sub
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r5)

#print axioms blockd13
#print axioms Bounds.blockd13

variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_d1 (k : Source x Y T V W P L) :
    d1 V W P L=
      blockd10 x+blockd11 x+blockd12 x+blockd13 x := by
  unfold d1
  rw [k.solveL11,k.l6,k.l7,k.solveL8,k.solveL9,k.p9,k.solveV2,k.solveV3,k.solveV4,k.solveV5,k.solveW2,k.solveW3]
  unfold blockd10 blockd11 blockd12 blockd13
  ring

theorem Bounds.decays_d1 (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 2 B (d1 V W P L) := by
  rw [k.equation_d1]
  exact (((h.blockd10).add h.blockd11).add h.blockd12).add h.blockd13

#print axioms Source.equation_d1
#print axioms Bounds.decays_d1

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
