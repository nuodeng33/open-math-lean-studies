import SecondPoleLinkPeakExtraMeasure

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockd00 (x : Raw K) :=
  1*1*1*x.y 17
    +1*1*1*x.y 29*x.y 28*x.y 24*(4/3)
    +1*1*1*x.y 28*x.y 28*x.y 25*(2/3)
    +1*(x.a*x.f)*x.y 29*x.y 28*(7/12)
    +1*x.d*1*x.y 21
    +1*x.d*x.d*x.y 29*x.y 28*(7/8)
    +(x.a^2)*1*1*x.y 29*x.y 28*x.y 28*(15/8)
    +(x.a^2)*1*1*x.y 29*x.y 24*(13/8)
    -1*1*1*x.y 21*x.y 28
    -1*1*1*x.y 20*x.y 29*(5/8)
    -1*1*1*x.y 29*x.y 28*x.y 28*x.y 28*(7/12)
    -1*1*1*x.y 25*x.y 24*(2/3)
    -1*(x.a*x.f)*x.y 25*(2/3)
    -1*x.d*1*x.y 29*x.y 24*(3/4)
    -1*x.d*x.d*x.y 25
    -(x.a^2)*1*1*x.y 21*(2)
    -(x.a^2)*1*1*x.y 28*x.y 25

theorem Bounds.blockd00 (h : Bounds v μ A B x) :
    Decays v μ 3 B (blockd00 x) := by
  obtain ⟨_,_,d2,d3,_,_,_,_,_⟩ := h.secondary
  obtain ⟨s0,_,_,s3,_,s5,_⟩ := h.small
  have w0 := ((d3).extend h.posB s0).extend s0
  have w1 := (d3).extend h.posB s5
  have w2 := ((d3).extend h.posB s3).extend s0
  have w3 := ((d3).extend h.posB s3).extend s3
  have w4 := ((d2).extend h.posB s0).extend s0
  have r0 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have r1 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r2 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r3 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r4 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have r5 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have r6 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r7 : v (15/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 8 (by decide) (by decide)
  have r8 : v (13/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13 8 (by decide) (by decide)
  exact (((((((((((((((((w0).right (h.label 17)).add
    (((((w0).right (h.label 29)).right (h.label 28)).right (h.label 24)).right r2)).add
    (((((w0).right (h.label 28)).right (h.label 28)).right (h.label 25)).right r3)).add
    ((((w1).right (h.label 29)).right (h.label 28)).right r1)).add
    ((w2).right (h.label 21))).add
    ((((w3).right (h.label 29)).right (h.label 28)).right r5)).add
    (((((w4).right (h.label 29)).right (h.label 28)).right (h.label 28)).right r7)).add
    ((((w4).right (h.label 29)).right (h.label 24)).right r8)).sub
    (((w0).right (h.label 21)).right (h.label 28))).sub
    ((((w0).right (h.label 20)).right (h.label 29)).right r0)).sub
    ((((((w0).right (h.label 29)).right (h.label 28)).right (h.label 28)).right (h.label 28)).right r1)).sub
    ((((w0).right (h.label 25)).right (h.label 24)).right r3)).sub
    (((w1).right (h.label 25)).right r3)).sub
    ((((w2).right (h.label 29)).right (h.label 24)).right r4)).sub
    ((w3).right (h.label 25))).sub
    (((w4).right (h.label 21)).right r6)).sub
    (((w4).right (h.label 28)).right (h.label 25))

#print axioms blockd00
#print axioms Bounds.blockd00

def blockd01 (x : Raw K) :=
  (x.a^2)*(x.a^2)*1*x.y 29*x.y 28*(167/24)
    +(x.a^2)*(x.a^2)*1*x.y 25*(4/3)
    +(x.a^2)*(x.a^2)*(x.a^2)*x.y 29*(1/4)
    +(x.a^2)*(x.a*x.f)*x.y 29*(5/3)
    +(x.a^2)*x.d*1*x.y 25*(7)
    +(x.a^2)*x.d*x.d*x.y 29*(15/2)
    +(x.a*x.z)*1*1*x.y 22*x.y 29*(1/2)
    +(x.a*x.z)*1*1*x.y 21*x.y 30*(1/2)
    +(x.a*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*(35301/65536)
    +(x.a*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*(73/96)
    +(x.a*x.z)*1*1*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*(593/384)
    +(x.a*x.z)*1*1*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*(191/96)
    -(x.a^2)*(x.a^2)*x.d*x.y 29*(45/2)
    -(x.a^2)*x.d*1*x.y 29*x.y 28*(47/4)
    -(x.a*x.z)*1*1*x.y 19
    -(x.a*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*(7219/12288)
    -(x.a*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*(7595/3072)

theorem Bounds.blockd01 (h : Bounds v μ A B x) :
    Decays v μ 3 B (blockd01 x) := by
  obtain ⟨_,_,d2,_,d4,_,_,_,_⟩ := h.secondary
  obtain ⟨s0,_,s2,s3,_,s5,_⟩ := h.small
  have w0 := ((d2).extend h.posB s2).extend s0
  have w1 := ((d2).extend h.posB s2).extend s2
  have w2 := ((d2).extend h.posB s2).extend s3
  have w3 := (d2).extend h.posB s5
  have w4 := ((d2).extend h.posB s3).extend s0
  have w5 := ((d2).extend h.posB s3).extend s3
  have w6 := ((d4).extend s0).extend s0
  have r0 : v (167/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 167 24 (by decide) (by decide)
  have r1 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r2 : v (1/4:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 4 (by decide) (by decide)
  have r3 : v (45/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 45 2 (by decide) (by decide)
  have r4 : v (5/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  have r5 : v (47/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 47 4 (by decide) (by decide)
  have r6 : v (7:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 7 (by decide)).le
  have r7 : v (15/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 2 (by decide) (by decide)
  have r8 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r9 : v (35301/65536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35301 65536 (by decide) (by decide)
  have r10 : v (7219/12288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7219 12288 (by decide) (by decide)
  have r11 : v (7595/3072:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7595 3072 (by decide) (by decide)
  have r12 : v (73/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 73 96 (by decide) (by decide)
  have r13 : v (593/384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 593 384 (by decide) (by decide)
  have r14 : v (191/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 191 96 (by decide) (by decide)
  exact (((((((((((((((((((w0).right (h.label 29)).right (h.label 28)).right r0).add
    (((w0).right (h.label 25)).right r1)).add
    (((w1).right (h.label 29)).right r2)).add
    (((w3).right (h.label 29)).right r4)).add
    (((w4).right (h.label 25)).right r6)).add
    (((w5).right (h.label 29)).right r7)).add
    ((((w6).right (h.label 22)).right (h.label 29)).right r8)).add
    ((((w6).right (h.label 21)).right (h.label 30)).right r8)).add
    ((((((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r9)).add
    ((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right h.z.le).right r12)).add
    ((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right h.z.le).right r13)).add
    ((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right h.z.le).right r14)).sub
    (((w2).right (h.label 29)).right r3)).sub
    ((((w4).right (h.label 29)).right (h.label 28)).right r5)).sub
    ((w6).right (h.label 19))).sub
    (((((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r10)).sub
    (((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right h.z.le).right r11)

#print axioms blockd01
#print axioms Bounds.blockd01

def blockd02 (x : Raw K) :=
  (x.a*x.z)*1*1*x.y 30*x.y 29*x.y 28*x.y 28*(77/32)
    +(x.a*x.z)*1*1*x.y 28*x.y 23*(2)
    +(x.a*x.z)*1*1*x.y 27*x.y 24*(2/3)
    +(x.a*x.z)*1*1*x.y 26*x.y 25*(2/3)
    +(x.a*x.z)*x.a*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*(631/768)
    +(x.a*x.z)*x.a*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*(493/768)
    +(x.a*x.z)*x.a*1*x.y 30*x.y 28*x.y 27*x.z*(1/12)
    +(x.a*x.z)*x.a*1*x.y 30*x.y 23*x.z*(21/8)
    -(x.a*x.z)*1*1*x.y 30*x.y 30*x.y 23*x.z*x.z*(57/64)
    -(x.a*x.z)*1*1*x.y 30*x.y 29*x.y 24*(83/96)
    -(x.a*x.z)*1*1*x.y 30*x.y 28*x.y 25*(25/12)
    -(x.a*x.z)*1*1*x.y 30*x.y 27*x.y 26*x.z*x.z
    -(x.a*x.z)*1*1*x.y 29*x.y 28*x.y 26*(25/12)
    -(x.a*x.z)*1*1*x.y 28*x.y 28*x.y 27*(2/3)
    -(x.a*x.z)*x.a*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*(35219/49152)
    -(x.a*x.z)*x.a*1*x.y 30*x.y 30*x.y 25*x.z*(11/8)
    -(x.a*x.z)*x.a*1*x.y 30*x.y 29*x.y 26*x.z*(167/48)

theorem Bounds.blockd02 (h : Bounds v μ A B x) :
    Decays v μ 3 B (blockd02 x) := by
  obtain ⟨_,_,_,_,d4,_,_,_,_⟩ := h.secondary
  obtain ⟨s0,s1,_,_,_,_,_⟩ := h.small
  have w0 := ((d4).extend s0).extend s0
  have w1 := ((d4).extend s1).extend s0
  have r0 : v (57/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 57 64 (by decide) (by decide)
  have r1 : v (77/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 77 32 (by decide) (by decide)
  have r2 : v (83/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 83 96 (by decide) (by decide)
  have r3 : v (25/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 12 (by decide) (by decide)
  have r4 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r5 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r6 : v (35219/49152:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35219 49152 (by decide) (by decide)
  have r7 : v (631/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 631 768 (by decide) (by decide)
  have r8 : v (493/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 493 768 (by decide) (by decide)
  have r9 : v (11/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 8 (by decide) (by decide)
  have r10 : v (167/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 167 48 (by decide) (by decide)
  have r11 : v (1/12:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 12 (by decide) (by decide)
  have r12 : v (21/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 8 (by decide) (by decide)
  exact (((((((((((((((((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right r1).add
    ((((w0).right (h.label 28)).right (h.label 23)).right r5)).add
    ((((w0).right (h.label 27)).right (h.label 24)).right r4)).add
    ((((w0).right (h.label 26)).right (h.label 25)).right r4)).add
    (((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r7)).add
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right r8)).add
    ((((((w1).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right r11)).add
    (((((w1).right (h.label 30)).right (h.label 23)).right h.z.le).right r12)).sub
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 23)).right h.z.le).right h.z.le).right r0)).sub
    (((((w0).right (h.label 30)).right (h.label 29)).right (h.label 24)).right r2)).sub
    (((((w0).right (h.label 30)).right (h.label 28)).right (h.label 25)).right r3)).sub
    ((((((w0).right (h.label 30)).right (h.label 27)).right (h.label 26)).right h.z.le).right h.z.le)).sub
    (((((w0).right (h.label 29)).right (h.label 28)).right (h.label 26)).right r3)).sub
    (((((w0).right (h.label 28)).right (h.label 28)).right (h.label 27)).right r4)).sub
    ((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right r6)).sub
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right r9)).sub
    ((((((w1).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right r10)

#print axioms blockd02
#print axioms Bounds.blockd02

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockd03 (x : Raw K) :=
  (x.a*x.z)*x.a*1*x.y 27*x.y 26*x.z*(4/3)
    +(x.a*x.z)*x.a*x.d*x.y 30*x.y 30*x.y 29*x.z*(669/64)
    +(x.a*x.z)*(x.a^2)*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(39/32)
    +(x.a*x.z)*(x.a^2)*1*x.y 30*x.y 29*x.y 28*(29/48)
    +(x.a*x.z)*(x.a^2)*1*x.y 28*x.y 27*(10/3)
    +(x.a*x.z)*(x.a^2)*x.a*x.y 30*x.y 27*x.z*(47/24)
    +(x.a*x.z)*(x.a^2)*(x.a^2)*x.y 30*x.y 29*(431/48)
    +(x.a*x.z)*(x.a^2)*x.d*x.y 30*x.y 29*(53/12)
    -(x.a*x.z)*x.a*x.d*x.y 30*x.y 27*x.z*(19/2)
    -(x.a*x.z)*(x.a^2)*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(2663/1536)
    -(x.a*x.z)*(x.a^2)*1*x.y 30*x.y 25*(2)
    -(x.a*x.z)*(x.a^2)*1*x.y 29*x.y 26*(1/6)
    -(x.a*x.z)*(x.a^2)*1*x.y 23*(1/3)
    -(x.a*x.z)*(x.a^2)*x.a*x.y 30*x.y 30*x.y 29*x.z*(945/256)
    -(x.a*x.z)*(x.a^2)*(x.a^2)*x.y 27*(7/3)
    -(x.a*x.z)*(x.a^2)*x.d*x.y 27*(28/3)
    -(x.a*x.z)*(x.a*x.f)*x.y 30*x.y 29*(7/8)

theorem Bounds.blockd03 (h : Bounds v μ A B x) :
    Decays v μ 3 B (blockd03 x) := by
  obtain ⟨_,_,_,_,d4,_,_,_,_⟩ := h.secondary
  obtain ⟨s0,s1,s2,s3,_,s5,_⟩ := h.small
  have w0 := ((d4).extend s1).extend s0
  have w1 := ((d4).extend s1).extend s3
  have w2 := ((d4).extend s2).extend s0
  have w3 := ((d4).extend s2).extend s1
  have w4 := ((d4).extend s2).extend s2
  have w5 := ((d4).extend s2).extend s3
  have w6 := (d4).extend s5
  have r0 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r1 : v (669/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 669 64 (by decide) (by decide)
  have r2 : v (19/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 2 (by decide) (by decide)
  have r3 : v (2663/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2663 1536 (by decide) (by decide)
  have r4 : v (39/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 39 32 (by decide) (by decide)
  have r5 : v (29/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 29 48 (by decide) (by decide)
  have r6 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r7 : v (1/6:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 6 (by decide) (by decide)
  have r8 : v (10/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10 3 (by decide) (by decide)
  have r9 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r10 : v (945/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 945 256 (by decide) (by decide)
  have r11 : v (47/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 47 24 (by decide) (by decide)
  have r12 : v (431/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 431 48 (by decide) (by decide)
  have r13 : v (7/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 3 (by decide) (by decide)
  have r14 : v (53/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 53 12 (by decide) (by decide)
  have r15 : v (28/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 28 3 (by decide) (by decide)
  have r16 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  exact ((((((((((((((((((((w0).right (h.label 27)).right (h.label 26)).right h.z.le).right r0).add
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r1)).add
    (((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r4)).add
    (((((w2).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r5)).add
    ((((w2).right (h.label 28)).right (h.label 27)).right r8)).add
    (((((w3).right (h.label 30)).right (h.label 27)).right h.z.le).right r11)).add
    ((((w4).right (h.label 30)).right (h.label 29)).right r12)).add
    ((((w5).right (h.label 30)).right (h.label 29)).right r14)).sub
    (((((w1).right (h.label 30)).right (h.label 27)).right h.z.le).right r2)).sub
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r3)).sub
    ((((w2).right (h.label 30)).right (h.label 25)).right r6)).sub
    ((((w2).right (h.label 29)).right (h.label 26)).right r7)).sub
    (((w2).right (h.label 23)).right r9)).sub
    ((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r10)).sub
    (((w4).right (h.label 27)).right r13)).sub
    (((w5).right (h.label 27)).right r15)).sub
    ((((w6).right (h.label 30)).right (h.label 29)).right r16)

#print axioms blockd03
#print axioms Bounds.blockd03

def blockd04 (x : Raw K) :=
  (x.a*x.z)*(x.a*x.f)*x.y 27
    +(x.a*x.z)*x.d*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(315/256)
    +(x.a*x.z)*x.d*1*x.y 30*x.y 25*(13/4)
    +(x.a*x.z)*x.d*1*x.y 29*x.y 26*(13/4)
    +(x.a*x.z)*x.d*x.d*x.y 27*(7)
    +(x.a*x.z)*x.f*x.y 30*x.y 27*x.z*(3/4)
    +x.b*1*1*1*x.y 20
    +x.b*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*x.z*x.z*(9517/12288)
    -(x.a*x.z)*x.d*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(19/16)
    -(x.a*x.z)*x.d*1*x.y 30*x.y 29*x.y 28*(21/16)
    -(x.a*x.z)*x.d*1*x.y 28*x.y 27*(2)
    -(x.a*x.z)*x.d*1*x.y 23*(4)
    -(x.a*x.z)*x.d*x.d*x.y 30*x.y 29*(49/8)
    -(x.a*x.z)*x.f*x.y 30*x.y 30*x.y 29*x.z*(133/192)
    -x.b*1*1*1*x.y 22*x.y 30*x.z*x.z*(1/2)
    -x.b*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*x.z*x.z*(36299/393216)
    -x.b*1*1*1*x.y 30*x.y 30*x.y 30*x.y 26*x.z*x.z*x.z*x.z*(103/384)

theorem Bounds.blockd04 (h : Bounds v μ A B x) :
    Decays v μ 3 B (blockd04 x) := by
  obtain ⟨d0,_,_,_,d4,_,_,_,_⟩ := h.secondary
  obtain ⟨s0,_,_,s3,s4,s5,_⟩ := h.small
  have w0 := (d4).extend s5
  have w1 := ((d4).extend s3).extend s0
  have w2 := ((d4).extend s3).extend s3
  have w3 := (d4).extend s4
  have w4 := (((d0).extend h.posB s0).extend s0).extend s0
  have r0 : v (315/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 315 256 (by decide) (by decide)
  have r1 : v (19/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 16 (by decide) (by decide)
  have r2 : v (21/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 16 (by decide) (by decide)
  have r3 : v (13/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13 4 (by decide) (by decide)
  have r4 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r5 : v (4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 4 (by decide)).le
  have r6 : v (49/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 8 (by decide) (by decide)
  have r7 : v (7:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 7 (by decide)).le
  have r8 : v (133/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 133 192 (by decide) (by decide)
  have r9 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have r10 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r11 : v (36299/393216:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 36299 393216 (by decide) (by decide)
  have r12 : v (9517/12288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9517 12288 (by decide) (by decide)
  have r13 : v (103/384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 103 384 (by decide) (by decide)
  exact (((((((((((((((((w0).right (h.label 27)).add
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r0)).add
    ((((w1).right (h.label 30)).right (h.label 25)).right r3)).add
    ((((w1).right (h.label 29)).right (h.label 26)).right r3)).add
    (((w2).right (h.label 27)).right r7)).add
    (((((w3).right (h.label 30)).right (h.label 27)).right h.z.le).right r9)).add
    ((w4).right (h.label 20))).add
    (((((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r12)).sub
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r1)).sub
    (((((w1).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r2)).sub
    ((((w1).right (h.label 28)).right (h.label 27)).right r4)).sub
    (((w1).right (h.label 23)).right r5)).sub
    ((((w2).right (h.label 30)).right (h.label 29)).right r6)).sub
    ((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r8)).sub
    ((((((w4).right (h.label 22)).right (h.label 30)).right h.z.le).right h.z.le).right r10)).sub
    ((((((((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r11)).sub
    ((((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r13)

#print axioms blockd04
#print axioms Bounds.blockd04

def blockd05 (x : Raw K) :=
  x.b*1*1*1*x.y 30*x.y 30*x.y 24*x.z*x.z*(15/64)
    +x.b*1*1*1*x.y 30*x.y 28*x.y 26*x.z*x.z*(7/12)
    +x.b*1*1*1*x.y 28*x.y 28*x.y 28*(2)
    +x.b*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*x.z*(1299/8192)
    +x.b*x.a*1*1*x.y 30*x.y 28*x.y 28*x.z*(15/4)
    +x.b*x.a*1*1*x.y 30*x.y 24*x.z*(13/4)
    +x.b*x.a*x.d*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(235/32)
    +x.b*x.a*x.d*1*x.y 26*x.z*(14)
    +x.b*x.a*x.d*x.d*x.y 30*x.z*(15)
    +x.b*(x.a^2)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(16105/2048)
    -x.b*1*1*1*x.y 30*x.y 30*x.y 28*x.y 28*x.z*x.z*(409/192)
    -x.b*1*1*1*x.y 26*x.y 26*x.z*x.z*(1/3)
    -x.b*x.a*1*1*x.y 22*x.z*(4)
    -x.b*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*x.z*(195/128)
    -x.b*x.a*1*1*x.y 30*x.y 30*x.y 26*x.z*x.z*x.z*(19/16)
    -x.b*x.a*1*1*x.y 28*x.y 26*x.z*(2)
    -x.b*x.a*x.d*1*x.y 30*x.y 28*x.z*(47/2)

theorem Bounds.blockd05 (h : Bounds v μ A B x) :
    Decays v μ 3 B (blockd05 x) := by
  obtain ⟨d0,_,_,_,_,_,_,_,_⟩ := h.secondary
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (((d0).extend h.posB s0).extend s0).extend s0
  have w1 := (((d0).extend h.posB s1).extend s0).extend s0
  have w2 := (((d0).extend h.posB s1).extend s3).extend s0
  have w3 := (((d0).extend h.posB s1).extend s3).extend s3
  have w4 := (((d0).extend h.posB s2).extend s0).extend s0
  have r0 : v (409/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 409 192 (by decide) (by decide)
  have r1 : v (15/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 64 (by decide) (by decide)
  have r2 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r3 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r4 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r5 : v (4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 4 (by decide)).le
  have r6 : v (1299/8192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1299 8192 (by decide) (by decide)
  have r7 : v (195/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 195 128 (by decide) (by decide)
  have r8 : v (19/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 16 (by decide) (by decide)
  have r9 : v (15/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 4 (by decide) (by decide)
  have r10 : v (13/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13 4 (by decide) (by decide)
  have r11 : v (235/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 235 32 (by decide) (by decide)
  have r12 : v (47/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 47 2 (by decide) (by decide)
  have r13 : v (14:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 14 (by decide)).le
  have r14 : v (15:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 15 (by decide)).le
  have r15 : v (16105/2048:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 16105 2048 (by decide) (by decide)
  exact ((((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 24)).right h.z.le).right h.z.le).right r1).add
    (((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 26)).right h.z.le).right h.z.le).right r2)).add
    (((((w0).right (h.label 28)).right (h.label 28)).right (h.label 28)).right r3)).add
    ((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r6)).add
    ((((((w1).right (h.label 30)).right (h.label 28)).right (h.label 28)).right h.z.le).right r9)).add
    (((((w1).right (h.label 30)).right (h.label 24)).right h.z.le).right r10)).add
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r11)).add
    ((((w2).right (h.label 26)).right h.z.le).right r13)).add
    ((((w3).right (h.label 30)).right h.z.le).right r14)).add
    ((((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r15)).sub
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 28)).right h.z.le).right h.z.le).right r0)).sub
    ((((((w0).right (h.label 26)).right (h.label 26)).right h.z.le).right h.z.le).right r4)).sub
    ((((w1).right (h.label 22)).right h.z.le).right r5)).sub
    (((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right r7)).sub
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right r8)).sub
    (((((w1).right (h.label 28)).right (h.label 26)).right h.z.le).right r3)).sub
    (((((w2).right (h.label 30)).right (h.label 28)).right h.z.le).right r12)

#print axioms blockd05
#print axioms Bounds.blockd05

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
