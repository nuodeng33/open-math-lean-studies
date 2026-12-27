import SecondPoleLinkPeakExtraMixed

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockm00 (x : Raw K) :=
  x.a*1*1*x.y 21*x.y 28
    +x.a*1*1*x.y 20*x.y 29*(5/4)
    +x.a*1*1*x.y 29*x.y 28*x.y 28*x.y 28*(7/12)
    +x.a*1*1*x.y 25*x.y 24*(2/3)
    +(x.a^3)*1*1*x.y 21*(1/3)
    +(x.a^3)*1*1*x.y 29*x.y 24*(3/2)
    +(x.a^3)*1*1*x.y 28*x.y 25*(5/3)
    +(x.a^3)*(x.a^2)*(x.a^2)*x.y 29*(4/3)
    +(x.a^3)*(x.a^2)*x.d*x.y 29*(6)
    -x.a*1*1*x.y 17*(2)
    -x.a*1*1*x.y 29*x.y 28*x.y 24*(4/3)
    -x.a*1*1*x.y 28*x.y 28*x.y 25*(2/3)
    -(x.a^3)*1*1*x.y 29*x.y 28*x.y 28*(7/12)
    -(x.a^3)*(x.a^2)*1*x.y 29*x.y 28
    -(x.a^3)*(x.a^2)*1*x.y 25
    -(x.a^3)*(x.a*x.f)*x.y 29*(5/6)
    -(x.a^3)*x.d*1*x.y 29*x.y 28*(17/6)

theorem Bounds.blockm00 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm00 x) := by
  obtain ⟨_,_,_,_,_,_,m6,_,m8,_,_,_⟩ := h.paired
  obtain ⟨s0,_,s2,s3,_,s5,_⟩ := h.small
  have w0 := ((m8).extend h.posM s0).extend s0
  have w1 := ((m6).extend h.posM s0).extend s0
  have w2 := ((m6).extend h.posM s2).extend s0
  have w3 := ((m6).extend h.posM s2).extend s2
  have w4 := ((m6).extend h.posM s2).extend s3
  have w5 := (m6).extend h.posM s5
  have w6 := ((m6).extend h.posM s3).extend s0
  have r0 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r1 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r2 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r3 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r4 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r5 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r6 : v (3/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have r7 : v (5/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  have r8 : v (6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have r9 : v (5/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 6 (by decide) (by decide)
  have r10 : v (17/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 17 6 (by decide) (by decide)
  exact ((((((((((((((((((w0).right (h.label 21)).right (h.label 28)).add
    ((((w0).right (h.label 20)).right (h.label 29)).right r0)).add
    ((((((w0).right (h.label 29)).right (h.label 28)).right (h.label 28)).right (h.label 28)).right r2)).add
    ((((w0).right (h.label 25)).right (h.label 24)).right r4)).add
    (((w1).right (h.label 21)).right r5)).add
    ((((w1).right (h.label 29)).right (h.label 24)).right r6)).add
    ((((w1).right (h.label 28)).right (h.label 25)).right r7)).add
    (((w3).right (h.label 29)).right r3)).add
    (((w4).right (h.label 29)).right r8)).sub
    (((w0).right (h.label 17)).right r1)).sub
    (((((w0).right (h.label 29)).right (h.label 28)).right (h.label 24)).right r3)).sub
    (((((w0).right (h.label 28)).right (h.label 28)).right (h.label 25)).right r4)).sub
    (((((w1).right (h.label 29)).right (h.label 28)).right (h.label 28)).right r2)).sub
    (((w2).right (h.label 29)).right (h.label 28))).sub
    ((w2).right (h.label 25))).sub
    (((w5).right (h.label 29)).right r9)).sub
    ((((w6).right (h.label 29)).right (h.label 28)).right r10)

#print axioms blockm00
#print axioms Bounds.blockm00

def blockm01 (x : Raw K) :=
  (x.a^3)*x.d*x.d*x.y 29*(10)
    +(x.a^2*x.f)*1*x.y 29*x.y 28
    +(x.a^2*x.f)*1*x.y 25
    +(x.a*x.b)*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*x.z*x.z*(237625/196608)
    +(x.a*x.b)*1*1*1*x.y 30*x.y 30*x.y 30*x.y 26*x.z*x.z*x.z*x.z*(4835/768)
    +(x.a*x.b)*1*1*1*x.y 30*x.y 30*x.y 28*x.y 28*x.z*x.z*(1081/48)
    +(x.a*x.b)*1*1*1*x.y 28*x.y 24*(32)
    +(x.a*x.b)*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*x.z*(653/32)
    -(x.a^3)*x.d*1*x.y 25*(16/3)
    -(x.a^2*x.f)*x.d*x.y 29*(5)
    -(x.a*x.b)*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*x.z*x.z*(58655/6144)
    -(x.a*x.b)*1*1*1*x.y 30*x.y 30*x.y 24*x.z*x.z*(325/32)
    -(x.a*x.b)*1*1*1*x.y 30*x.y 28*x.y 26*x.z*x.z*(235/12)
    -(x.a*x.b)*1*1*1*x.y 28*x.y 28*x.y 28*(14)
    -(x.a*x.b)*1*1*1*x.y 26*x.y 26*x.z*x.z*(2/3)
    -(x.a*x.b)*x.a*1*1*x.y 22*x.z
    -(x.a*x.b)*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*x.z*(15537/4096)

theorem Bounds.blockm01 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm01 x) := by
  obtain ⟨_,m1,_,_,_,_,m6,m7,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,_,s3,_,_,_⟩ := h.small
  have w0 := ((m6).extend h.posM s3).extend s0
  have w1 := ((m6).extend h.posM s3).extend s3
  have w2 := (m7).extend h.posM s0
  have w3 := (m7).extend h.posM s3
  have w4 := (((m1).extend h.posM s0).extend s0).extend s0
  have w5 := (((m1).extend h.posM s1).extend s0).extend s0
  have r0 : v (16/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 16 3 (by decide) (by decide)
  have r1 : v (10:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 10 (by decide)).le
  have r2 : v (5:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 5 (by decide)).le
  have r3 : v (237625/196608:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 237625 196608 (by decide) (by decide)
  have r4 : v (58655/6144:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 58655 6144 (by decide) (by decide)
  have r5 : v (4835/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4835 768 (by decide) (by decide)
  have r6 : v (1081/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1081 48 (by decide) (by decide)
  have r7 : v (325/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 325 32 (by decide) (by decide)
  have r8 : v (235/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 235 12 (by decide) (by decide)
  have r9 : v (14:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 14 (by decide)).le
  have r10 : v (32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 32 (by decide)).le
  have r11 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r12 : v (15537/4096:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15537 4096 (by decide) (by decide)
  have r13 : v (653/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 653 32 (by decide) (by decide)
  exact ((((((((((((((((((w1).right (h.label 29)).right r1).add
    (((w2).right (h.label 29)).right (h.label 28))).add
    ((w2).right (h.label 25))).add
    ((((((((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r3)).add
    ((((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r5)).add
    ((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 28)).right h.z.le).right h.z.le).right r6)).add
    ((((w4).right (h.label 28)).right (h.label 24)).right r10)).add
    (((((((((w5).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right r13)).sub
    (((w0).right (h.label 25)).right r0)).sub
    (((w3).right (h.label 29)).right r2)).sub
    (((((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r4)).sub
    (((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 24)).right h.z.le).right h.z.le).right r7)).sub
    (((((((w4).right (h.label 30)).right (h.label 28)).right (h.label 26)).right h.z.le).right h.z.le).right r8)).sub
    (((((w4).right (h.label 28)).right (h.label 28)).right (h.label 28)).right r9)).sub
    ((((((w4).right (h.label 26)).right (h.label 26)).right h.z.le).right h.z.le).right r11)).sub
    (((w5).right (h.label 22)).right h.z.le)).sub
    ((((((((((((w5).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r12)

#print axioms blockm01
#print axioms Bounds.blockm01

def blockm02 (x : Raw K) :=
  (x.a*x.b)*x.a*1*1*x.y 30*x.y 24*x.z*(27)
    +(x.a*x.b)*x.a*1*1*x.y 28*x.y 26*x.z*(27)
    +(x.a*x.b)*x.a*x.d*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(15/4)
    +(x.a*x.b)*x.a*x.d*1*x.y 30*x.y 28*x.z*(3)
    +(x.a*x.b)*x.a*x.d*x.d*x.y 30*x.z*(90)
    +(x.a*x.b)*(x.a^2)*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(1543/48)
    +(x.a*x.b)*(x.a^2)*1*1*x.y 24*(202/3)
    +(x.a*x.b)*(x.a^2)*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(145/12)
    +(x.a*x.b)*(x.a^2)*x.a*1*x.y 26*x.z*(199/3)
    -(x.a*x.b)*x.a*1*1*x.y 30*x.y 30*x.y 26*x.z*x.z*x.z*(51/2)
    -(x.a*x.b)*x.a*1*1*x.y 30*x.y 28*x.y 28*x.z*(87/4)
    -(x.a*x.b)*x.a*x.d*1*x.y 26*x.z*(72)
    -(x.a*x.b)*(x.a^2)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(7975/1024)
    -(x.a*x.b)*(x.a^2)*1*1*x.y 30*x.y 26*x.z*x.z*(235/12)
    -(x.a*x.b)*(x.a^2)*1*1*x.y 28*x.y 28*(64/3)
    -(x.a*x.b)*(x.a^2)*x.a*1*x.y 30*x.y 28*x.z*(157/6)
    -(x.a*x.b)*(x.a^2)*x.a*x.d*x.y 30*x.z*(60)

theorem Bounds.blockm02 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm02 x) := by
  obtain ⟨_,m1,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (((m1).extend h.posM s1).extend s0).extend s0
  have w1 := (((m1).extend h.posM s1).extend s3).extend s0
  have w2 := (((m1).extend h.posM s1).extend s3).extend s3
  have w3 := (((m1).extend h.posM s2).extend s0).extend s0
  have w4 := (((m1).extend h.posM s2).extend s1).extend s0
  have w5 := (((m1).extend h.posM s2).extend s1).extend s3
  have r0 : v (51/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 51 2 (by decide) (by decide)
  have r1 : v (87/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 87 4 (by decide) (by decide)
  have r2 : v (27:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 27 (by decide)).le
  have r3 : v (15/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 4 (by decide) (by decide)
  have r4 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have r5 : v (72:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 72 (by decide)).le
  have r6 : v (90:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 90 (by decide)).le
  have r7 : v (7975/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7975 1024 (by decide) (by decide)
  have r8 : v (1543/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1543 48 (by decide) (by decide)
  have r9 : v (235/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 235 12 (by decide) (by decide)
  have r10 : v (64/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 64 3 (by decide) (by decide)
  have r11 : v (202/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 202 3 (by decide) (by decide)
  have r12 : v (145/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 145 12 (by decide) (by decide)
  have r13 : v (157/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 157 6 (by decide) (by decide)
  have r14 : v (199/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 199 3 (by decide) (by decide)
  have r15 : v (60:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 60 (by decide)).le
  exact ((((((((((((((((((((w0).right (h.label 30)).right (h.label 24)).right h.z.le).right r2).add
    (((((w0).right (h.label 28)).right (h.label 26)).right h.z.le).right r2)).add
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r3)).add
    (((((w1).right (h.label 30)).right (h.label 28)).right h.z.le).right r4)).add
    ((((w2).right (h.label 30)).right h.z.le).right r6)).add
    (((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r8)).add
    (((w3).right (h.label 24)).right r11)).add
    ((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r12)).add
    ((((w4).right (h.label 26)).right h.z.le).right r14)).sub
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right r0)).sub
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 28)).right h.z.le).right r1)).sub
    ((((w1).right (h.label 26)).right h.z.le).right r5)).sub
    ((((((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r7)).sub
    ((((((w3).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r9)).sub
    ((((w3).right (h.label 28)).right (h.label 28)).right r10)).sub
    (((((w4).right (h.label 30)).right (h.label 28)).right h.z.le).right r13)).sub
    ((((w5).right (h.label 30)).right h.z.le).right r15)

#print axioms blockm02
#print axioms Bounds.blockm02

def blockm03 (x : Raw K) :=
  (x.a*x.b)*(x.a^2)*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(885/16)
    +(x.a*x.b)*(x.a^2)*(x.a^2)*(x.a^2)*(244/3)
    +(x.a*x.b)*(x.a^2)*(x.a^2)*x.d*(360)
    +(x.a*x.b)*(x.a*x.f)*1*x.y 30*x.y 30*x.z*x.z*(5/8)
    +(x.a*x.b)*(x.a*x.f)*1*x.y 28*(28)
    +(x.a*x.b)*(x.a*x.f)*x.a*x.y 30*x.z*(38)
    +(x.a*x.b)*x.d*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(5385/512)
    +(x.a*x.b)*x.d*1*1*x.y 30*x.y 26*x.z*x.z*(54)
    +(x.a*x.b)*x.d*1*1*x.y 28*x.y 28*(48)
    +(x.a*x.b)*x.d*x.d*1*x.y 30*x.y 30*x.z*x.z*(15/4)
    -(x.a*x.b)*(x.a^2)*(x.a^2)*1*x.y 28*(122)
    -(x.a*x.b)*(x.a^2)*(x.a^2)*x.a*x.y 30*x.z*(125)
    -(x.a*x.b)*(x.a^2)*x.d*1*x.y 30*x.y 30*x.z*x.z*(175/4)
    -(x.a*x.b)*(x.a*x.f)*(x.a^2)*(236/3)
    -(x.a*x.b)*(x.a*x.f)*x.d*(84)
    -(x.a*x.b)*x.d*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(213/4)
    -(x.a*x.b)*x.d*1*1*x.y 24*(84)

theorem Bounds.blockm03 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm03 x) := by
  obtain ⟨_,m1,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,s5,_⟩ := h.small
  have w0 := (((m1).extend h.posM s2).extend s2).extend s0
  have w1 := (((m1).extend h.posM s2).extend s2).extend s1
  have w2 := (((m1).extend h.posM s2).extend s2).extend s2
  have w3 := (((m1).extend h.posM s2).extend s2).extend s3
  have w4 := (((m1).extend h.posM s2).extend s3).extend s0
  have w5 := ((m1).extend h.posM s5).extend s0
  have w6 := ((m1).extend h.posM s5).extend s1
  have w7 := ((m1).extend h.posM s5).extend s2
  have w8 := ((m1).extend h.posM s5).extend s3
  have w9 := (((m1).extend h.posM s3).extend s0).extend s0
  have w10 := (((m1).extend h.posM s3).extend s3).extend s0
  have r0 : v (885/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 885 16 (by decide) (by decide)
  have r1 : v (122:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 122 (by decide)).le
  have r2 : v (125:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 125 (by decide)).le
  have r3 : v (244/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 244 3 (by decide) (by decide)
  have r4 : v (360:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 360 (by decide)).le
  have r5 : v (175/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 175 4 (by decide) (by decide)
  have r6 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have r7 : v (28:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 28 (by decide)).le
  have r8 : v (38:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 38 (by decide)).le
  have r9 : v (236/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 236 3 (by decide) (by decide)
  have r10 : v (84:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 84 (by decide)).le
  have r11 : v (5385/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5385 512 (by decide) (by decide)
  have r12 : v (213/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 213 4 (by decide) (by decide)
  have r13 : v (54:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 54 (by decide)).le
  have r14 : v (48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 48 (by decide)).le
  have r15 : v (15/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 4 (by decide) (by decide)
  exact (((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r0).add
    ((w2).right r3)).add
    ((w3).right r4)).add
    ((((((w5).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r6)).add
    (((w5).right (h.label 28)).right r7)).add
    ((((w6).right (h.label 30)).right h.z.le).right r8)).add
    ((((((((((w9).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r11)).add
    ((((((w9).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r13)).add
    ((((w9).right (h.label 28)).right (h.label 28)).right r14)).add
    ((((((w10).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r15)).sub
    (((w0).right (h.label 28)).right r1)).sub
    ((((w1).right (h.label 30)).right h.z.le).right r2)).sub
    ((((((w4).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r5)).sub
    ((w7).right r9)).sub
    ((w8).right r10)).sub
    (((((((w9).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r12)).sub
    (((w9).right (h.label 24)).right r10)

#print axioms blockm03
#print axioms Bounds.blockm03

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockm04 (x : Raw K) :=
  (x.a*x.b)*x.f*1*x.y 30*x.y 28*x.z*(67/6)
    +(x.a*x.b)*x.f*1*x.y 26*x.z*(8/3)
    +(x.a*x.b)*(x.f^2)*(16/3)
    +(x.a*x.g)*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(95/96)
    +(x.a*x.g)*1*1*x.y 28*x.y 28*(4/3)
    +(x.a*x.g)*1*1*x.y 24*(14/3)
    +(x.a*x.g)*x.a*1*x.y 30*x.y 28*x.z*(21/4)
    +(x.a*x.g)*x.a*1*x.y 26*x.z*(3)
    +(x.a*x.g)*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(5/8)
    +(x.a*x.g)*(x.a^2)*1*x.y 28*(34/3)
    -(x.a*x.b)*x.d*x.d*1*x.y 28*(30)
    -(x.a*x.b)*x.f*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(335/96)
    -(x.a*x.b)*x.f*x.d*x.y 30*x.z*(37)
    -(x.a*x.g)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(1105/3072)
    -(x.a*x.g)*1*1*x.y 30*x.y 26*x.z*x.z*(13/4)
    -(x.a*x.g)*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(105/64)
    -(x.a*x.g)*x.a*x.d*x.y 30*x.z*(22)

theorem Bounds.blockm04 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm04 x) := by
  obtain ⟨_,m1,_,m3,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,s4,_,s6⟩ := h.small
  have w0 := (((m1).extend h.posM s3).extend s3).extend s0
  have w1 := ((m1).extend h.posM s4).extend s0
  have w2 := ((m1).extend h.posM s4).extend s3
  have w3 := (m1).extend h.posM s6
  have w4 := ((m3).extend h.posM s0).extend s0
  have w5 := ((m3).extend h.posM s1).extend s0
  have w6 := ((m3).extend h.posM s1).extend s3
  have w7 := ((m3).extend h.posM s2).extend s0
  have r0 : v (30:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 30 (by decide)).le
  have r1 : v (335/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 335 96 (by decide) (by decide)
  have r2 : v (67/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 67 6 (by decide) (by decide)
  have r3 : v (8/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 8 3 (by decide) (by decide)
  have r4 : v (37:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 37 (by decide)).le
  have r5 : v (16/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 16 3 (by decide) (by decide)
  have r6 : v (1105/3072:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1105 3072 (by decide) (by decide)
  have r7 : v (95/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 95 96 (by decide) (by decide)
  have r8 : v (13/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13 4 (by decide) (by decide)
  have r9 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r10 : v (14/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 14 3 (by decide) (by decide)
  have r11 : v (105/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 105 64 (by decide) (by decide)
  have r12 : v (21/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 4 (by decide) (by decide)
  have r13 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have r14 : v (22:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 22 (by decide)).le
  have r15 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have r16 : v (34/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 34 3 (by decide) (by decide)
  exact ((((((((((((((((((((w1).right (h.label 30)).right (h.label 28)).right h.z.le).right r2).add
    ((((w1).right (h.label 26)).right h.z.le).right r3)).add
    ((w3).right r5)).add
    (((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r7)).add
    ((((w4).right (h.label 28)).right (h.label 28)).right r9)).add
    (((w4).right (h.label 24)).right r10)).add
    (((((w5).right (h.label 30)).right (h.label 28)).right h.z.le).right r12)).add
    ((((w5).right (h.label 26)).right h.z.le).right r13)).add
    ((((((w7).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r15)).add
    (((w7).right (h.label 28)).right r16)).sub
    (((w0).right (h.label 28)).right r0)).sub
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r1)).sub
    ((((w2).right (h.label 30)).right h.z.le).right r4)).sub
    ((((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r6)).sub
    ((((((w4).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r8)).sub
    ((((((((w5).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r11)).sub
    ((((w6).right (h.label 30)).right h.z.le).right r14)

#print axioms blockm04
#print axioms Bounds.blockm04

def blockm05 (x : Raw K) :=
  (x.a*x.g)*(x.a^2)*x.a*x.y 30*x.z*(53/6)
    +(x.a*x.g)*(x.a^2)*(x.a^2)*(4)
    +(x.a*x.g)*(x.a*x.f)*(2)
    +(x.a*x.g)*x.d*1*x.y 30*x.y 30*x.z*x.z*(87/16)
    +(x.a*x.g)*x.d*x.d*(28)
    +(x.a*x.g)*x.f*x.y 30*x.z*(2)
    +(x.b*x.f)*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(11/12)
    +(x.b*x.f)*1*1*x.y 28*x.y 28*(4/3)
    +(x.b*x.f)*1*1*x.y 24*(14/3)
    +(x.b*x.f)*x.d*1*x.y 30*x.y 30*x.z*x.z*(87/16)
    +(x.b*x.f)*x.d*x.d*(28)
    +(x.b*x.f)*x.f*x.y 30*x.z*(3/4)
    -(x.a*x.g)*(x.a^2)*x.d*(92/3)
    -(x.a*x.g)*x.d*1*x.y 28*(18)
    -(x.b*x.f)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(345/1024)
    -(x.b*x.f)*1*1*x.y 30*x.y 26*x.z*x.z*(19/6)
    -(x.b*x.f)*x.d*1*x.y 28*(18)

theorem Bounds.blockm05 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm05 x) := by
  obtain ⟨_,_,m2,m3,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,s4,s5,_⟩ := h.small
  have w0 := ((m3).extend h.posM s2).extend s1
  have w1 := ((m3).extend h.posM s2).extend s2
  have w2 := ((m3).extend h.posM s2).extend s3
  have w3 := (m3).extend h.posM s5
  have w4 := ((m3).extend h.posM s3).extend s0
  have w5 := ((m3).extend h.posM s3).extend s3
  have w6 := (m3).extend h.posM s4
  have w7 := ((m2).extend h.posM s0).extend s0
  have w8 := ((m2).extend h.posM s3).extend s0
  have w9 := ((m2).extend h.posM s3).extend s3
  have w10 := (m2).extend h.posM s4
  have r0 : v (53/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 53 6 (by decide) (by decide)
  have r1 : v (4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 4 (by decide)).le
  have r2 : v (92/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 92 3 (by decide) (by decide)
  have r3 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r4 : v (87/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 87 16 (by decide) (by decide)
  have r5 : v (18:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 18 (by decide)).le
  have r6 : v (28:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 28 (by decide)).le
  have r7 : v (345/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 345 1024 (by decide) (by decide)
  have r8 : v (11/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 12 (by decide) (by decide)
  have r9 : v (19/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 6 (by decide) (by decide)
  have r10 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r11 : v (14/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 14 3 (by decide) (by decide)
  have r12 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  exact (((((((((((((((((((w0).right (h.label 30)).right h.z.le).right r0).add
    ((w1).right r1)).add
    ((w3).right r3)).add
    ((((((w4).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r4)).add
    ((w5).right r6)).add
    ((((w6).right (h.label 30)).right h.z.le).right r3)).add
    (((((((w7).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r8)).add
    ((((w7).right (h.label 28)).right (h.label 28)).right r10)).add
    (((w7).right (h.label 24)).right r11)).add
    ((((((w8).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r4)).add
    ((w9).right r6)).add
    ((((w10).right (h.label 30)).right h.z.le).right r12)).sub
    ((w2).right r2)).sub
    (((w4).right (h.label 28)).right r5)).sub
    ((((((((((w7).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r7)).sub
    ((((((w7).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r9)).sub
    (((w8).right (h.label 28)).right r5)

#print axioms blockm05
#print axioms Bounds.blockm05

def blockm06 (x : Raw K) :=
  (x.b*x.z)*1*1*x.y 22*x.y 28
    +(x.b*x.z)*1*1*x.y 20*x.y 30*(5/4)
    +(x.b*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*x.z*x.z*(12901/24576)
    +(x.b*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 24*x.z*x.z*(235/384)
    +(x.b*x.z)*1*1*x.y 30*x.y 30*x.y 28*x.y 26*x.z*x.z*(119/64)
    +(x.b*x.z)*1*1*x.y 30*x.y 28*x.y 28*x.y 28*(7/12)
    +(x.b*x.z)*1*1*x.y 26*x.y 24*(2/3)
    +(x.b*x.z)*x.d*1*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*(7/64)
    -(x.b*x.z)*1*1*x.y 22*x.y 30*x.y 30*x.z*x.z*(55/64)
    -(x.b*x.z)*1*1*x.y 18*(2)
    -(x.b*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*x.z*x.z*(9225/131072)
    -(x.b*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 26*x.z*x.z*x.z*x.z*(6935/12288)
    -(x.b*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 28*x.y 28*x.z*x.z*(287/256)
    -(x.b*x.z)*1*1*x.y 30*x.y 28*x.y 24*(4/3)
    -(x.b*x.z)*1*1*x.y 30*x.y 26*x.y 26*x.z*x.z*(2/3)
    -(x.b*x.z)*1*1*x.y 28*x.y 28*x.y 26*(2/3)
    -(x.b*x.z)*x.d*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(35/1024)

theorem Bounds.blockm06 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm06 x) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m10,_⟩ := h.paired
  obtain ⟨s0,_,_,s3,_,_,_⟩ := h.small
  have w0 := ((m10).extend s0).extend s0
  have w1 := ((m10).extend s3).extend s0
  have r0 : v (55/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 55 64 (by decide) (by decide)
  have r1 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r2 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r3 : v (9225/131072:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9225 131072 (by decide) (by decide)
  have r4 : v (12901/24576:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 12901 24576 (by decide) (by decide)
  have r5 : v (6935/12288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 6935 12288 (by decide) (by decide)
  have r6 : v (287/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 287 256 (by decide) (by decide)
  have r7 : v (235/384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 235 384 (by decide) (by decide)
  have r8 : v (119/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 119 64 (by decide) (by decide)
  have r9 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r10 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r11 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r12 : v (35/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 1024 (by decide) (by decide)
  have r13 : v (7/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 64 (by decide) (by decide)
  exact ((((((((((((((((((w0).right (h.label 22)).right (h.label 28)).add
    ((((w0).right (h.label 20)).right (h.label 30)).right r1)).add
    ((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r4)).add
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 24)).right h.z.le).right h.z.le).right r7)).add
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 26)).right h.z.le).right h.z.le).right r8)).add
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 28)).right (h.label 28)).right r9)).add
    ((((w0).right (h.label 26)).right (h.label 24)).right r11)).add
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r13)).sub
    (((((((w0).right (h.label 22)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r0)).sub
    (((w0).right (h.label 18)).right r2)).sub
    (((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r3)).sub
    (((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r5)).sub
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 28)).right h.z.le).right h.z.le).right r6)).sub
    (((((w0).right (h.label 30)).right (h.label 28)).right (h.label 24)).right r10)).sub
    (((((((w0).right (h.label 30)).right (h.label 26)).right (h.label 26)).right h.z.le).right h.z.le).right r11)).sub
    (((((w0).right (h.label 28)).right (h.label 28)).right (h.label 26)).right r11)).sub
    (((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r12)

#print axioms blockm06
#print axioms Bounds.blockm06

def blockm07 (x : Raw K) :=
  x.e*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(375/2048)
    +x.e*1*1*x.y 30*x.y 26*x.z*x.z*(5/8)
    +x.e*1*1*x.y 28*x.y 28
    +x.e*x.a*1*x.y 30*x.y 28*x.z*(5/4)
    +x.e*(x.a^2)*1*x.y 28*(3)
    +x.e*(x.a^2)*x.a*x.y 30*x.z*(3)
    +x.e*x.d*1*x.y 30*x.y 30*x.z*x.z*(63/64)
    -(x.b*x.z)*x.d*1*x.y 30*x.y 30*x.y 26*x.z*x.z*(1/8)
    -x.e*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(61/64)
    -x.e*1*1*x.y 24
    -x.e*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(25/64)
    -x.e*x.a*1*x.y 26*x.z
    -x.e*x.a*x.d*x.y 30*x.z*(3/4)
    -x.e*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(15/16)
    -x.e*(x.a^2)*(x.a^2)*(2)
    -x.e*(x.a^2)*x.d*(9)
    -x.e*x.d*1*x.y 28*(3)

theorem Bounds.blockm07 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm07 x) := by
  obtain ⟨_,_,_,_,_,m5,_,_,_,_,m10,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := ((m10).extend s3).extend s0
  have w1 := ((m5).extend h.posM s0).extend s0
  have w2 := ((m5).extend h.posM s1).extend s0
  have w3 := ((m5).extend h.posM s1).extend s3
  have w4 := ((m5).extend h.posM s2).extend s0
  have w5 := ((m5).extend h.posM s2).extend s1
  have w6 := ((m5).extend h.posM s2).extend s2
  have w7 := ((m5).extend h.posM s2).extend s3
  have w8 := ((m5).extend h.posM s3).extend s0
  have r0 : v (1/8:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 8 (by decide) (by decide)
  have r1 : v (375/2048:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 375 2048 (by decide) (by decide)
  have r2 : v (61/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 61 64 (by decide) (by decide)
  have r3 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have r4 : v (25/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 64 (by decide) (by decide)
  have r5 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r6 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have r7 : v (15/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 16 (by decide) (by decide)
  have r8 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have r9 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r10 : v (9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 9 (by decide)).le
  have r11 : v (63/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 63 64 (by decide) (by decide)
  exact (((((((((((((((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r1).add
    ((((((w1).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r3)).add
    (((w1).right (h.label 28)).right (h.label 28))).add
    (((((w2).right (h.label 30)).right (h.label 28)).right h.z.le).right r5)).add
    (((w4).right (h.label 28)).right r8)).add
    ((((w5).right (h.label 30)).right h.z.le).right r8)).add
    ((((((w8).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r11)).sub
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r0)).sub
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r2)).sub
    ((w1).right (h.label 24))).sub
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r4)).sub
    (((w2).right (h.label 26)).right h.z.le)).sub
    ((((w3).right (h.label 30)).right h.z.le).right r6)).sub
    ((((((w4).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r7)).sub
    ((w6).right r9)).sub
    ((w7).right r10)).sub
    (((w8).right (h.label 28)).right r8)

#print axioms blockm07
#print axioms Bounds.blockm07

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockm08 (x : Raw K) :=
  x.e*x.d*x.d*(3)
    +x.f*1*x.y 29*x.y 24*(1/4)
    +x.f*x.d*x.y 25*(2/3)
    +(x.f*x.g)*1*x.y 28*(4/3)
    +(x.g*x.z)*1*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*(49/768)
    +(x.g*x.z)*1*x.y 30*x.y 24*(1/4)
    +(x.g*x.z)*x.d*x.y 30*x.y 30*x.y 30*x.z*x.z*(35/192)
    +(x.g*x.z)*x.d*x.y 26*(2/3)
    -x.e*x.f*x.y 30*x.z*(1/4)
    -x.f*1*x.y 21*(1/3)
    -x.f*x.d*x.y 29*x.y 28*(7/12)
    -(x.f*x.g)*1*x.y 30*x.y 30*x.z*x.z*(35/96)
    -(x.f*x.g)*x.d*(4)
    -(x.g*x.z)*1*x.y 22*(1/3)
    -(x.g*x.z)*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(133/8192)
    -(x.g*x.z)*1*x.y 30*x.y 30*x.y 26*x.z*x.z*(9/64)
    -(x.g*x.z)*x.d*x.y 30*x.y 28*(7/12)

theorem Bounds.blockm08 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm08 x) := by
  obtain ⟨_,_,_,_,m4,m5,_,_,_,m9,_,m11⟩ := h.paired
  obtain ⟨s0,_,_,s3,s4,_,_⟩ := h.small
  have w0 := ((m5).extend h.posM s3).extend s3
  have w1 := (m5).extend h.posM s4
  have w2 := (m9).extend h.posM s0
  have w3 := (m9).extend h.posM s3
  have w4 := (m4).extend h.posM s0
  have w5 := (m4).extend h.posM s3
  have w6 := (m11).extend s0
  have w7 := (m11).extend s3
  have r0 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have r1 : v (1/4:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 4 (by decide) (by decide)
  have r2 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r3 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r4 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r5 : v (35/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 96 (by decide) (by decide)
  have r6 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r7 : v (4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 4 (by decide)).le
  have r8 : v (133/8192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 133 8192 (by decide) (by decide)
  have r9 : v (49/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 768 (by decide) (by decide)
  have r10 : v (9/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 64 (by decide) (by decide)
  have r11 : v (35/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 192 (by decide) (by decide)
  exact (((((((((((((((((w0).right r0).add
    ((((w2).right (h.label 29)).right (h.label 24)).right r1)).add
    (((w3).right (h.label 25)).right r4)).add
    (((w4).right (h.label 28)).right r6)).add
    ((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r9)).add
    ((((w6).right (h.label 30)).right (h.label 24)).right r1)).add
    (((((((w7).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r11)).add
    (((w7).right (h.label 26)).right r4)).sub
    ((((w1).right (h.label 30)).right h.z.le).right r1)).sub
    (((w2).right (h.label 21)).right r2)).sub
    ((((w3).right (h.label 29)).right (h.label 28)).right r3)).sub
    ((((((w4).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r5)).sub
    ((w5).right r7)).sub
    (((w6).right (h.label 22)).right r2)).sub
    (((((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r8)).sub
    (((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r10)).sub
    ((((w7).right (h.label 30)).right (h.label 28)).right r3)

#print axioms blockm08
#print axioms Bounds.blockm08

def blockm09 (x : Raw K) :=
  x.z*1*1*1*x.y 22*x.y 30*x.y 30*x.y 29*x.z*x.z*(1865/1536)
    +x.z*1*1*1*x.y 22*x.y 25*(2/3)
    +x.z*1*1*1*x.y 21*x.y 30*x.y 30*x.y 30*x.z*x.z*(625/1536)
    +x.z*1*1*1*x.y 21*x.y 26*(2/3)
    +x.z*1*1*1*x.y 20*x.y 27*(2/3)
    +x.z*1*1*1*x.y 19*x.y 28
    +x.z*1*1*1*x.y 18*x.y 29*(1/2)
    +x.z*1*1*1*x.y 17*x.y 30*(1/2)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*x.z*x.z*(12218425/37748736)
    -x.z*1*1*1*x.y 22*x.y 30*x.y 27*x.z*x.z
    -x.z*1*1*1*x.y 22*x.y 29*x.y 28*(29/24)
    -x.z*1*1*1*x.y 21*x.y 30*x.y 28*(29/24)
    -x.z*1*1*1*x.y 20*x.y 30*x.y 29*(43/48)
    -x.z*1*1*1*x.y 19*x.y 30*x.y 30*x.z*x.z*(29/64)
    -x.z*1*1*1*x.y 15
    -x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*x.z*x.z*(411625/1179648)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*x.z*x.z*(2630453/1179648)

theorem Bounds.blockm09 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm09 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,_,_,_,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s0).extend s0).extend s0
  have r0 : v (1865/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1865 1536 (by decide) (by decide)
  have r1 : v (29/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 29 24 (by decide) (by decide)
  have r2 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r3 : v (625/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 625 1536 (by decide) (by decide)
  have r4 : v (43/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 43 48 (by decide) (by decide)
  have r5 : v (29/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 29 64 (by decide) (by decide)
  have r6 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r7 : v (12218425/37748736:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 12218425 37748736 (by decide) (by decide)
  have r8 : v (411625/1179648:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 411625 1179648 (by decide) (by decide)
  have r9 : v (2630453/1179648:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2630453 1179648 (by decide) (by decide)
  exact (((((((((((((((((((((((w0).right (h.label 22)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r0).add
    ((((w0).right (h.label 22)).right (h.label 25)).right r2)).add
    ((((((((w0).right (h.label 21)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r3)).add
    ((((w0).right (h.label 21)).right (h.label 26)).right r2)).add
    ((((w0).right (h.label 20)).right (h.label 27)).right r2)).add
    (((w0).right (h.label 19)).right (h.label 28))).add
    ((((w0).right (h.label 18)).right (h.label 29)).right r6)).add
    ((((w0).right (h.label 17)).right (h.label 30)).right r6)).add
    ((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r7)).sub
    ((((((w0).right (h.label 22)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le)).sub
    (((((w0).right (h.label 22)).right (h.label 29)).right (h.label 28)).right r1)).sub
    (((((w0).right (h.label 21)).right (h.label 30)).right (h.label 28)).right r1)).sub
    (((((w0).right (h.label 20)).right (h.label 30)).right (h.label 29)).right r4)).sub
    (((((((w0).right (h.label 19)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r5)).sub
    ((w0).right (h.label 15))).sub
    (((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r8)).sub
    (((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r9)

#print axioms blockm09
#print axioms Bounds.blockm09

def blockm010 (x : Raw K) :=
  x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*x.z*x.z*(37625/98304)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*x.z*x.z*(550165/294912)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*x.z*x.z*(18899/9216)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.y 28*x.z*x.z*(20405/4608)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 28*x.y 23*x.z*x.z*(163/96)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 27*x.y 24*x.z*x.z*(277/192)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 26*x.y 25*x.z*x.z*(35/24)
    +x.z*1*1*1*x.y 30*x.y 29*x.y 28*x.y 24*(19/6)
    +x.z*1*1*1*x.y 30*x.y 29*x.y 26*x.y 26*x.z*x.z*(419/288)
    +x.z*1*1*1*x.y 30*x.y 28*x.y 28*x.y 25*(23/12)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 23*x.z*x.z*x.z*x.z*(5125/12288)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 24*x.z*x.z*(9997/6144)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 28*x.y 25*x.z*x.z*(2911/1536)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 27*x.y 26*x.z*x.z*x.z*x.z*(7655/4608)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 29*x.y 28*x.y 26*x.z*x.z*(25253/4608)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 28*x.y 28*x.y 27*x.z*x.z*(871/288)
    -x.z*1*1*1*x.y 30*x.y 29*x.y 28*x.y 28*x.y 28*(217/96)

theorem Bounds.blockm010 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm010 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,_,_,_,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s0).extend s0).extend s0
  have r0 : v (37625/98304:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 37625 98304 (by decide) (by decide)
  have r1 : v (550165/294912:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 550165 294912 (by decide) (by decide)
  have r2 : v (18899/9216:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 18899 9216 (by decide) (by decide)
  have r3 : v (5125/12288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5125 12288 (by decide) (by decide)
  have r4 : v (20405/4608:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 20405 4608 (by decide) (by decide)
  have r5 : v (9997/6144:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9997 6144 (by decide) (by decide)
  have r6 : v (2911/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2911 1536 (by decide) (by decide)
  have r7 : v (7655/4608:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7655 4608 (by decide) (by decide)
  have r8 : v (25253/4608:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25253 4608 (by decide) (by decide)
  have r9 : v (871/288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 871 288 (by decide) (by decide)
  have r10 : v (163/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 163 96 (by decide) (by decide)
  have r11 : v (277/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 277 192 (by decide) (by decide)
  have r12 : v (35/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 24 (by decide) (by decide)
  have r13 : v (217/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 217 96 (by decide) (by decide)
  have r14 : v (19/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 6 (by decide) (by decide)
  have r15 : v (419/288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 419 288 (by decide) (by decide)
  have r16 : v (23/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 12 (by decide) (by decide)
  exact (((((((((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r0).add
    ((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r1)).add
    ((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r2)).add
    ((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right h.z.le).right h.z.le).right r4)).add
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 23)).right h.z.le).right h.z.le).right r10)).add
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.label 24)).right h.z.le).right h.z.le).right r11)).add
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 26)).right (h.label 25)).right h.z.le).right h.z.le).right r12)).add
    ((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 24)).right r14)).add
    ((((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 26)).right (h.label 26)).right h.z.le).right h.z.le).right r15)).add
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 28)).right (h.label 25)).right r16)).sub
    (((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 23)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r3)).sub
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 24)).right h.z.le).right h.z.le).right r5)).sub
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 25)).right h.z.le).right h.z.le).right r6)).sub
    (((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r7)).sub
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 26)).right h.z.le).right h.z.le).right r8)).sub
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 28)).right (h.label 27)).right h.z.le).right h.z.le).right r9)).sub
    (((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right (h.label 28)).right r13)

#print axioms blockm010
#print axioms Bounds.blockm010

def blockm011 (x : Raw K) :=
  x.z*1*1*1*x.y 30*x.y 28*x.y 27*x.y 26*x.z*x.z*(113/36)
    +x.z*1*1*1*x.y 29*x.y 28*x.y 28*x.y 26*(23/12)
    +x.z*1*1*1*x.y 28*x.y 28*x.y 28*x.y 27*(2/3)
    +x.z*1*1*1*x.y 24*x.y 23
    +x.z*x.a*1*1*x.y 22*x.y 27*x.z*(4/3)
    +x.z*x.a*1*1*x.y 19*x.y 30*x.z*(7/4)
    +x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*x.z*(14225/16384)
    -x.z*1*1*1*x.y 30*x.y 26*x.y 23*x.z*x.z*(29/24)
    -x.z*1*1*1*x.y 30*x.y 25*x.y 24*(5/4)
    -x.z*1*1*1*x.y 29*x.y 26*x.y 24*(5/4)
    -x.z*1*1*1*x.y 28*x.y 28*x.y 23
    -x.z*1*1*1*x.y 28*x.y 27*x.y 24*(4/3)
    -x.z*1*1*1*x.y 28*x.y 26*x.y 25*(4/3)
    -x.z*1*1*1*x.y 27*x.y 26*x.y 26*x.z*x.z*(5/9)
    -x.z*x.a*1*1*x.y 22*x.y 30*x.y 29*x.z*(29/12)
    -x.z*x.a*1*1*x.y 21*x.y 30*x.y 30*x.z*(75/64)
    -x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*x.z*(638575/786432)

theorem Bounds.blockm011 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm011 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,_,_,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s0).extend s0).extend s0
  have w1 := (((m0).extend h.posM s1).extend s0).extend s0
  have r0 : v (113/36:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 113 36 (by decide) (by decide)
  have r1 : v (29/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 29 24 (by decide) (by decide)
  have r2 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r3 : v (23/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 12 (by decide) (by decide)
  have r4 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r5 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r6 : v (5/9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 9 (by decide) (by decide)
  have r7 : v (29/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 29 12 (by decide) (by decide)
  have r8 : v (75/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 75 64 (by decide) (by decide)
  have r9 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have r10 : v (638575/786432:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 638575 786432 (by decide) (by decide)
  have r11 : v (14225/16384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 14225 16384 (by decide) (by decide)
  exact (((((((((((((((((((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 27)).right (h.label 26)).right h.z.le).right h.z.le).right r0).add
    ((((((w0).right (h.label 29)).right (h.label 28)).right (h.label 28)).right (h.label 26)).right r3)).add
    ((((((w0).right (h.label 28)).right (h.label 28)).right (h.label 28)).right (h.label 27)).right r4)).add
    (((w0).right (h.label 24)).right (h.label 23))).add
    (((((w1).right (h.label 22)).right (h.label 27)).right h.z.le).right r5)).add
    (((((w1).right (h.label 19)).right (h.label 30)).right h.z.le).right r9)).add
    (((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r11)).sub
    (((((((w0).right (h.label 30)).right (h.label 26)).right (h.label 23)).right h.z.le).right h.z.le).right r1)).sub
    (((((w0).right (h.label 30)).right (h.label 25)).right (h.label 24)).right r2)).sub
    (((((w0).right (h.label 29)).right (h.label 26)).right (h.label 24)).right r2)).sub
    ((((w0).right (h.label 28)).right (h.label 28)).right (h.label 23))).sub
    (((((w0).right (h.label 28)).right (h.label 27)).right (h.label 24)).right r5)).sub
    (((((w0).right (h.label 28)).right (h.label 26)).right (h.label 25)).right r5)).sub
    (((((((w0).right (h.label 27)).right (h.label 26)).right (h.label 26)).right h.z.le).right h.z.le).right r6)).sub
    ((((((w1).right (h.label 22)).right (h.label 30)).right (h.label 29)).right h.z.le).right r7)).sub
    ((((((w1).right (h.label 21)).right (h.label 30)).right (h.label 30)).right h.z.le).right r8)).sub
    ((((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r10)

#print axioms blockm011
#print axioms Bounds.blockm011

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
