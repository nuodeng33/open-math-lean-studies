import SecondPoleLinkPeakExtraMid2
import SecondPoleLinkPeakExtraHighThree

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockm012 (x : Raw K) :=
  x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*x.z*(12803/3072)
    +x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 23*x.z*x.z*x.z*(875/768)
    +x.z*x.a*1*1*x.y 30*x.y 30*x.y 29*x.y 24*x.z*(481/192)
    +x.z*x.a*1*1*x.y 30*x.y 30*x.y 28*x.y 25*x.z*(193/64)
    +x.z*x.a*1*1*x.y 30*x.y 30*x.y 27*x.y 26*x.z*x.z*x.z*(189/64)
    +x.z*x.a*1*1*x.y 30*x.y 29*x.y 28*x.y 26*x.z*(191/32)
    +x.z*x.a*1*1*x.y 30*x.y 28*x.y 28*x.y 27*x.z*(5/2)
    +x.z*x.a*1*1*x.y 26*x.y 23*x.z*(5/3)
    -x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*x.z*(11975/12288)
    -x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*x.z*(7525/2048)
    -x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*x.z*(2725/768)
    -x.z*x.a*1*1*x.y 30*x.y 30*x.y 29*x.y 28*x.y 28*x.z*(3815/768)
    -x.z*x.a*1*1*x.y 30*x.y 28*x.y 23*x.z*(31/12)
    -x.z*x.a*1*1*x.y 30*x.y 27*x.y 24*x.z*(7/4)
    -x.z*x.a*1*1*x.y 30*x.y 26*x.y 25*x.z*(7/3)
    -x.z*x.a*1*1*x.y 29*x.y 26*x.y 26*x.z*(4/3)
    -x.z*x.a*1*1*x.y 28*x.y 27*x.y 26*x.z*(2)

theorem Bounds.blockm012 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm012 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,_,_,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s1).extend s0).extend s0
  have r0 : v (12803/3072:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 12803 3072 (by decide) (by decide)
  have r1 : v (11975/12288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11975 12288 (by decide) (by decide)
  have r2 : v (7525/2048:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7525 2048 (by decide) (by decide)
  have r3 : v (2725/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2725 768 (by decide) (by decide)
  have r4 : v (875/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 875 768 (by decide) (by decide)
  have r5 : v (3815/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3815 768 (by decide) (by decide)
  have r6 : v (481/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 481 192 (by decide) (by decide)
  have r7 : v (193/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 193 64 (by decide) (by decide)
  have r8 : v (189/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 189 64 (by decide) (by decide)
  have r9 : v (191/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 191 32 (by decide) (by decide)
  have r10 : v (5/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 2 (by decide) (by decide)
  have r11 : v (31/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 31 12 (by decide) (by decide)
  have r12 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have r13 : v (7/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 3 (by decide) (by decide)
  have r14 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r15 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r16 : v (5/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  exact ((((((((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right r0).add
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 23)).right h.z.le).right h.z.le).right h.z.le).right r4)).add
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 24)).right h.z.le).right r6)).add
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 25)).right h.z.le).right r7)).add
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right r8)).add
    (((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 26)).right h.z.le).right r9)).add
    (((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 28)).right (h.label 27)).right h.z.le).right r10)).add
    (((((w0).right (h.label 26)).right (h.label 23)).right h.z.le).right r16)).sub
    ((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right h.z.le).right h.z.le).right r1)).sub
    ((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right r2)).sub
    ((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r3)).sub
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right h.z.le).right r5)).sub
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 23)).right h.z.le).right r11)).sub
    ((((((w0).right (h.label 30)).right (h.label 27)).right (h.label 24)).right h.z.le).right r12)).sub
    ((((((w0).right (h.label 30)).right (h.label 26)).right (h.label 25)).right h.z.le).right r13)).sub
    ((((((w0).right (h.label 29)).right (h.label 26)).right (h.label 26)).right h.z.le).right r14)).sub
    ((((((w0).right (h.label 28)).right (h.label 27)).right (h.label 26)).right h.z.le).right r15)

#print axioms blockm012
#print axioms Bounds.blockm012

def blockm013 (x : Raw K) :=
  x.z*x.a*x.d*1*x.y 30*x.y 29*x.y 26*x.z*(19/48)
    +x.z*x.a*x.d*1*x.y 30*x.y 28*x.y 27*x.z*(5/6)
    +x.z*x.a*x.d*1*x.y 30*x.y 23*x.z*(1/4)
    +x.z*x.a*x.d*x.d*x.y 30*x.y 30*x.y 29*x.z*(7/16)
    +x.z*(x.a^2)*1*1*x.y 22*x.y 29*(5/8)
    +x.z*(x.a^2)*1*1*x.y 21*x.y 30*(5/8)
    +x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*(67921/196608)
    +x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*(75/256)
    -x.z*x.a*x.d*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*(7/6144)
    -x.z*x.a*x.d*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*(11/768)
    -x.z*x.a*x.d*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*(175/384)
    -x.z*x.a*x.d*1*x.y 30*x.y 30*x.y 25*x.z*(5/16)
    -x.z*x.a*x.d*1*x.y 27*x.y 26*x.z*(2/3)
    -x.z*x.a*x.d*x.d*x.y 30*x.y 27*x.z*(1/2)
    -x.z*(x.a^2)*1*1*x.y 19
    -x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*(1115/3072)
    -x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*(1407/1024)

theorem Bounds.blockm013 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm013 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s1).extend s3).extend s0
  have w1 := (((m0).extend h.posM s1).extend s3).extend s3
  have w2 := (((m0).extend h.posM s2).extend s0).extend s0
  have r0 : v (7/6144:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 6144 (by decide) (by decide)
  have r1 : v (11/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 768 (by decide) (by decide)
  have r2 : v (175/384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 175 384 (by decide) (by decide)
  have r3 : v (5/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 16 (by decide) (by decide)
  have r4 : v (19/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 48 (by decide) (by decide)
  have r5 : v (5/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 6 (by decide) (by decide)
  have r6 : v (1/4:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 4 (by decide) (by decide)
  have r7 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r8 : v (7/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 16 (by decide) (by decide)
  have r9 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r10 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have r11 : v (67921/196608:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 67921 196608 (by decide) (by decide)
  have r12 : v (1115/3072:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1115 3072 (by decide) (by decide)
  have r13 : v (1407/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1407 1024 (by decide) (by decide)
  have r14 : v (75/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 75 256 (by decide) (by decide)
  exact (((((((((((((((((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right r4).add
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right r5)).add
    (((((w0).right (h.label 30)).right (h.label 23)).right h.z.le).right r6)).add
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r8)).add
    ((((w2).right (h.label 22)).right (h.label 29)).right r10)).add
    ((((w2).right (h.label 21)).right (h.label 30)).right r10)).add
    ((((((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r11)).add
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right h.z.le).right r14)).sub
    ((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right r0)).sub
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r1)).sub
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right r2)).sub
    ((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right r3)).sub
    (((((w0).right (h.label 27)).right (h.label 26)).right h.z.le).right r7)).sub
    (((((w1).right (h.label 30)).right (h.label 27)).right h.z.le).right r9)).sub
    ((w2).right (h.label 19))).sub
    (((((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r12)).sub
    (((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right h.z.le).right r13)

#print axioms blockm013
#print axioms Bounds.blockm013

def blockm014 (x : Raw K) :=
  x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*(221/192)
    +x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*(37/32)
    +x.z*(x.a^2)*1*1*x.y 30*x.y 29*x.y 28*x.y 28*(49/48)
    +x.z*(x.a^2)*1*1*x.y 27*x.y 24*(5/3)
    +x.z*(x.a^2)*x.a*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*(305/1152)
    +x.z*(x.a^2)*x.a*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*(823/576)
    -x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 23*x.z*x.z*(5/16)
    -x.z*(x.a^2)*1*1*x.y 30*x.y 29*x.y 24*(185/96)
    -x.z*(x.a^2)*1*1*x.y 30*x.y 28*x.y 25*(3/8)
    -x.z*(x.a^2)*1*1*x.y 30*x.y 27*x.y 26*x.z*x.z*(23/24)
    -x.z*(x.a^2)*1*1*x.y 29*x.y 28*x.y 26*(1/8)
    -x.z*(x.a^2)*1*1*x.y 28*x.y 28*x.y 27*(2/3)
    -x.z*(x.a^2)*x.a*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*(5353/18432)
    -x.z*(x.a^2)*x.a*1*x.y 30*x.y 30*x.y 25*x.z*(11/96)
    -x.z*(x.a^2)*x.a*1*x.y 30*x.y 29*x.y 26*x.z*(331/288)
    -x.z*(x.a^2)*x.a*1*x.y 30*x.y 28*x.y 27*x.z*(53/36)
    -x.z*(x.a^2)*x.a*1*x.y 30*x.y 23*x.z*(11/12)

theorem Bounds.blockm014 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm014 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,_,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s2).extend s0).extend s0
  have w1 := (((m0).extend h.posM s2).extend s1).extend s0
  have r0 : v (221/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 221 192 (by decide) (by decide)
  have r1 : v (37/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 37 32 (by decide) (by decide)
  have r2 : v (5/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 16 (by decide) (by decide)
  have r3 : v (49/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 48 (by decide) (by decide)
  have r4 : v (185/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 185 96 (by decide) (by decide)
  have r5 : v (3/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  have r6 : v (23/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 24 (by decide) (by decide)
  have r7 : v (1/8:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 8 (by decide) (by decide)
  have r8 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r9 : v (5/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  have r10 : v (5353/18432:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5353 18432 (by decide) (by decide)
  have r11 : v (305/1152:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 305 1152 (by decide) (by decide)
  have r12 : v (823/576:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 823 576 (by decide) (by decide)
  have r13 : v (11/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 96 (by decide) (by decide)
  have r14 : v (331/288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 331 288 (by decide) (by decide)
  have r15 : v (53/36:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 53 36 (by decide) (by decide)
  have r16 : v (11/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 12 (by decide) (by decide)
  exact (((((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right h.z.le).right r0).add
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right h.z.le).right r1)).add
    ((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right r3)).add
    ((((w0).right (h.label 27)).right (h.label 24)).right r9)).add
    (((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r11)).add
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right r12)).sub
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 23)).right h.z.le).right h.z.le).right r2)).sub
    (((((w0).right (h.label 30)).right (h.label 29)).right (h.label 24)).right r4)).sub
    (((((w0).right (h.label 30)).right (h.label 28)).right (h.label 25)).right r5)).sub
    (((((((w0).right (h.label 30)).right (h.label 27)).right (h.label 26)).right h.z.le).right h.z.le).right r6)).sub
    (((((w0).right (h.label 29)).right (h.label 28)).right (h.label 26)).right r7)).sub
    (((((w0).right (h.label 28)).right (h.label 28)).right (h.label 27)).right r8)).sub
    ((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right r10)).sub
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right r13)).sub
    ((((((w1).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right r14)).sub
    ((((((w1).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right r15)).sub
    (((((w1).right (h.label 30)).right (h.label 23)).right h.z.le).right r16)

#print axioms blockm014
#print axioms Bounds.blockm014

def blockm015 (x : Raw K) :=
  x.z*(x.a^2)*x.a*1*x.y 27*x.y 26*x.z*(7/9)
    +x.z*(x.a^2)*x.a*x.d*x.y 30*x.y 27*x.z*(55/12)
    +x.z*(x.a^2)*(x.a^2)*1*x.y 30*x.y 29*x.y 28*(329/96)
    +x.z*(x.a^2)*(x.a^2)*1*x.y 30*x.y 25*(37/24)
    +x.z*(x.a^2)*(x.a^2)*1*x.y 29*x.y 26*(11/8)
    +x.z*(x.a^2)*(x.a^2)*1*x.y 23*(1/3)
    +x.z*(x.a^2)*(x.a^2)*x.a*x.y 30*x.y 30*x.y 29*x.z*(737/192)
    +x.z*(x.a^2)*(x.a^2)*(x.a^2)*x.y 27*(16/9)
    +x.z*(x.a^2)*(x.a^2)*x.d*x.y 27*(26/3)
    -x.z*(x.a^2)*x.a*x.d*x.y 30*x.y 30*x.y 29*x.z*(79/48)
    -x.z*(x.a^2)*(x.a^2)*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(489/1024)
    -x.z*(x.a^2)*(x.a^2)*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(5/32)
    -x.z*(x.a^2)*(x.a^2)*1*x.y 28*x.y 27*(10/3)
    -x.z*(x.a^2)*(x.a^2)*x.a*x.y 30*x.y 27*x.z*(25/12)
    -x.z*(x.a^2)*(x.a^2)*(x.a^2)*x.y 30*x.y 29*(539/144)
    -x.z*(x.a^2)*(x.a^2)*x.d*x.y 30*x.y 29*(377/24)
    -x.z*(x.a^2)*x.d*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(63/256)

theorem Bounds.blockm015 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm015 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s2).extend s1).extend s0
  have w1 := (((m0).extend h.posM s2).extend s1).extend s3
  have w2 := (((m0).extend h.posM s2).extend s2).extend s0
  have w3 := (((m0).extend h.posM s2).extend s2).extend s1
  have w4 := (((m0).extend h.posM s2).extend s2).extend s2
  have w5 := (((m0).extend h.posM s2).extend s2).extend s3
  have w6 := (((m0).extend h.posM s2).extend s3).extend s0
  have r0 : v (7/9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 9 (by decide) (by decide)
  have r1 : v (79/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 79 48 (by decide) (by decide)
  have r2 : v (55/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 55 12 (by decide) (by decide)
  have r3 : v (489/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 489 1024 (by decide) (by decide)
  have r4 : v (5/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 32 (by decide) (by decide)
  have r5 : v (329/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 329 96 (by decide) (by decide)
  have r6 : v (37/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 37 24 (by decide) (by decide)
  have r7 : v (11/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 8 (by decide) (by decide)
  have r8 : v (10/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10 3 (by decide) (by decide)
  have r9 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r10 : v (737/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 737 192 (by decide) (by decide)
  have r11 : v (25/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 12 (by decide) (by decide)
  have r12 : v (539/144:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 539 144 (by decide) (by decide)
  have r13 : v (16/9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 16 9 (by decide) (by decide)
  have r14 : v (377/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 377 24 (by decide) (by decide)
  have r15 : v (26/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 26 3 (by decide) (by decide)
  have r16 : v (63/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 63 256 (by decide) (by decide)
  exact ((((((((((((((((((((w0).right (h.label 27)).right (h.label 26)).right h.z.le).right r0).add
    (((((w1).right (h.label 30)).right (h.label 27)).right h.z.le).right r2)).add
    (((((w2).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r5)).add
    ((((w2).right (h.label 30)).right (h.label 25)).right r6)).add
    ((((w2).right (h.label 29)).right (h.label 26)).right r7)).add
    (((w2).right (h.label 23)).right r9)).add
    ((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r10)).add
    (((w4).right (h.label 27)).right r13)).add
    (((w5).right (h.label 27)).right r15)).sub
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r1)).sub
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r3)).sub
    (((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r4)).sub
    ((((w2).right (h.label 28)).right (h.label 27)).right r8)).sub
    (((((w3).right (h.label 30)).right (h.label 27)).right h.z.le).right r11)).sub
    ((((w4).right (h.label 30)).right (h.label 29)).right r12)).sub
    ((((w5).right (h.label 30)).right (h.label 29)).right r14)).sub
    ((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r16)

#print axioms blockm015
#print axioms Bounds.blockm015

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockm016 (x : Raw K) :=
  x.z*(x.a^2)*x.d*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(11/32)
    +x.z*(x.a^2)*x.d*1*x.y 30*x.y 29*x.y 28*(7/16)
    +x.z*(x.a^2)*x.d*1*x.y 23*(2)
    +x.z*(x.a^2)*x.d*x.d*x.y 30*x.y 29*(7/4)
    +x.z*(x.a*x.f)*1*x.y 29*x.y 26*(1/6)
    +x.z*(x.a*x.f)*1*x.y 28*x.y 27*(2/3)
    +x.z*(x.a*x.f)*(x.a^2)*x.y 30*x.y 29*(127/36)
    -x.z*(x.a^2)*x.d*1*x.y 30*x.y 25*(3/4)
    -x.z*(x.a^2)*x.d*1*x.y 29*x.y 26*(5/4)
    -x.z*(x.a^2)*x.d*x.d*x.y 27*(2)
    -x.z*(x.a*x.f)*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(7/768)
    -x.z*(x.a*x.f)*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(5/192)
    -x.z*(x.a*x.f)*1*x.y 30*x.y 29*x.y 28*(7/16)
    -x.z*(x.a*x.f)*1*x.y 30*x.y 25*(1/12)
    -x.z*(x.a*x.f)*1*x.y 23*(1/3)
    -x.z*(x.a*x.f)*x.a*x.y 30*x.y 30*x.y 29*x.z*(67/192)
    -x.z*(x.a*x.f)*x.a*x.y 30*x.y 27*x.z*(5/24)

theorem Bounds.blockm016 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm016 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,s5,_⟩ := h.small
  have w0 := (((m0).extend h.posM s2).extend s3).extend s0
  have w1 := (((m0).extend h.posM s2).extend s3).extend s3
  have w2 := ((m0).extend h.posM s5).extend s0
  have w3 := ((m0).extend h.posM s5).extend s1
  have w4 := ((m0).extend h.posM s5).extend s2
  have r0 : v (11/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 32 (by decide) (by decide)
  have r1 : v (7/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 16 (by decide) (by decide)
  have r2 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have r3 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r4 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r5 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have r6 : v (7/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 768 (by decide) (by decide)
  have r7 : v (5/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 192 (by decide) (by decide)
  have r8 : v (1/12:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 12 (by decide) (by decide)
  have r9 : v (1/6:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 6 (by decide) (by decide)
  have r10 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r11 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r12 : v (67/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 67 192 (by decide) (by decide)
  have r13 : v (5/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 24 (by decide) (by decide)
  have r14 : v (127/36:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 127 36 (by decide) (by decide)
  exact ((((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r0).add
    (((((w0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r1)).add
    (((w0).right (h.label 23)).right r4)).add
    ((((w1).right (h.label 30)).right (h.label 29)).right r5)).add
    ((((w2).right (h.label 29)).right (h.label 26)).right r9)).add
    ((((w2).right (h.label 28)).right (h.label 27)).right r10)).add
    ((((w4).right (h.label 30)).right (h.label 29)).right r14)).sub
    ((((w0).right (h.label 30)).right (h.label 25)).right r2)).sub
    ((((w0).right (h.label 29)).right (h.label 26)).right r3)).sub
    (((w1).right (h.label 27)).right r4)).sub
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r6)).sub
    (((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r7)).sub
    (((((w2).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r1)).sub
    ((((w2).right (h.label 30)).right (h.label 25)).right r8)).sub
    (((w2).right (h.label 23)).right r11)).sub
    ((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r12)).sub
    (((((w3).right (h.label 30)).right (h.label 27)).right h.z.le).right r13)

#print axioms blockm016
#print axioms Bounds.blockm016

def blockm017 (x : Raw K) :=
  x.z*(x.a*x.f)*x.d*x.y 30*x.y 29*(7/6)
    +x.z*x.d*1*1*x.y 22*x.y 29*(5/4)
    +x.z*x.d*1*1*x.y 21*x.y 30*(5/4)
    +x.z*x.d*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*(74795/98304)
    +x.z*x.d*1*1*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*(799/768)
    +x.z*x.d*1*1*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*(1961/768)
    +x.z*x.d*1*1*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*(127/48)
    +x.z*x.d*1*1*x.y 30*x.y 29*x.y 28*x.y 28*(35/12)
    -x.z*(x.a*x.f)*(x.a^2)*x.y 27*(17/9)
    -x.z*(x.a*x.f)*x.d*x.y 27*(4/3)
    -x.z*x.d*1*1*x.y 19*(2)
    -x.z*x.d*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*(2509/3072)
    -x.z*x.d*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*(10325/3072)
    -x.z*x.d*1*1*x.y 30*x.y 30*x.y 23*x.z*x.z*(19/16)
    -x.z*x.d*1*1*x.y 30*x.y 29*x.y 24*(73/48)
    -x.z*x.d*1*1*x.y 30*x.y 28*x.y 25*(8/3)
    -x.z*x.d*1*1*x.y 30*x.y 27*x.y 26*x.z*x.z*(7/4)

theorem Bounds.blockm017 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm017 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,_,s2,s3,_,s5,_⟩ := h.small
  have w0 := ((m0).extend h.posM s5).extend s2
  have w1 := ((m0).extend h.posM s5).extend s3
  have w2 := (((m0).extend h.posM s3).extend s0).extend s0
  have r0 : v (17/9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 17 9 (by decide) (by decide)
  have r1 : v (7/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 6 (by decide) (by decide)
  have r2 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r3 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r4 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r5 : v (74795/98304:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 74795 98304 (by decide) (by decide)
  have r6 : v (2509/3072:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2509 3072 (by decide) (by decide)
  have r7 : v (10325/3072:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10325 3072 (by decide) (by decide)
  have r8 : v (799/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 799 768 (by decide) (by decide)
  have r9 : v (1961/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1961 768 (by decide) (by decide)
  have r10 : v (127/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 127 48 (by decide) (by decide)
  have r11 : v (19/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 16 (by decide) (by decide)
  have r12 : v (35/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 12 (by decide) (by decide)
  have r13 : v (73/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 73 48 (by decide) (by decide)
  have r14 : v (8/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 8 3 (by decide) (by decide)
  have r15 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  exact (((((((((((((((((((w1).right (h.label 30)).right (h.label 29)).right r1).add
    ((((w2).right (h.label 22)).right (h.label 29)).right r3)).add
    ((((w2).right (h.label 21)).right (h.label 30)).right r3)).add
    ((((((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r5)).add
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right h.z.le).right r8)).add
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right h.z.le).right r9)).add
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right h.z.le).right r10)).add
    ((((((w2).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right r12)).sub
    (((w0).right (h.label 27)).right r0)).sub
    (((w1).right (h.label 27)).right r2)).sub
    (((w2).right (h.label 19)).right r4)).sub
    (((((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r6)).sub
    (((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right h.z.le).right r7)).sub
    (((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 23)).right h.z.le).right h.z.le).right r11)).sub
    (((((w2).right (h.label 30)).right (h.label 29)).right (h.label 24)).right r13)).sub
    (((((w2).right (h.label 30)).right (h.label 28)).right (h.label 25)).right r14)).sub
    (((((((w2).right (h.label 30)).right (h.label 27)).right (h.label 26)).right h.z.le).right h.z.le).right r15)

#print axioms blockm017
#print axioms Bounds.blockm017

def blockm018 (x : Raw K) :=
  x.z*x.d*1*1*x.y 28*x.y 23*(2)
    +x.z*x.d*1*1*x.y 27*x.y 24*(2/3)
    +x.z*x.d*1*1*x.y 26*x.y 25*(4/3)
    +x.z*x.d*x.d*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(21/128)
    +x.z*x.d*x.d*1*x.y 30*x.y 29*x.y 28*(7/32)
    +x.z*x.d*x.d*1*x.y 30*x.y 25*(3/4)
    +x.z*x.d*x.d*1*x.y 29*x.y 26*(3/4)
    +x.z*x.d*x.d*x.d*x.y 27*(4/3)
    +x.z*x.f*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*(655/4608)
    +x.z*x.f*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*(385/1152)
    -x.z*x.d*1*1*x.y 29*x.y 28*x.y 26*(8/3)
    -x.z*x.d*1*1*x.y 28*x.y 28*x.y 27*(2/3)
    -x.z*x.d*x.d*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(5/32)
    -x.z*x.d*x.d*1*x.y 28*x.y 27
    -x.z*x.d*x.d*1*x.y 23
    -x.z*x.d*x.d*x.d*x.y 30*x.y 29*(7/6)
    -x.z*x.f*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*(9863/73728)

theorem Bounds.blockm018 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm018 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,_,_,s3,s4,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s3).extend s0).extend s0
  have w1 := (((m0).extend h.posM s3).extend s3).extend s0
  have w2 := (((m0).extend h.posM s3).extend s3).extend s3
  have w3 := ((m0).extend h.posM s4).extend s0
  have r0 : v (8/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 8 3 (by decide) (by decide)
  have r1 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r2 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r3 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r4 : v (21/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 128 (by decide) (by decide)
  have r5 : v (5/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 32 (by decide) (by decide)
  have r6 : v (7/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 32 (by decide) (by decide)
  have r7 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have r8 : v (7/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 6 (by decide) (by decide)
  have r9 : v (9863/73728:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9863 73728 (by decide) (by decide)
  have r10 : v (655/4608:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 655 4608 (by decide) (by decide)
  have r11 : v (385/1152:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 385 1152 (by decide) (by decide)
  exact (((((((((((((((((((w0).right (h.label 28)).right (h.label 23)).right r2).add
    ((((w0).right (h.label 27)).right (h.label 24)).right r1)).add
    ((((w0).right (h.label 26)).right (h.label 25)).right r3)).add
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r4)).add
    (((((w1).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r6)).add
    ((((w1).right (h.label 30)).right (h.label 25)).right r7)).add
    ((((w1).right (h.label 29)).right (h.label 26)).right r7)).add
    (((w2).right (h.label 27)).right r3)).add
    (((((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r10)).add
    (((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right r11)).sub
    (((((w0).right (h.label 29)).right (h.label 28)).right (h.label 26)).right r0)).sub
    (((((w0).right (h.label 28)).right (h.label 28)).right (h.label 27)).right r1)).sub
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r5)).sub
    (((w1).right (h.label 28)).right (h.label 27))).sub
    ((w1).right (h.label 23))).sub
    ((((w2).right (h.label 30)).right (h.label 29)).right r8)).sub
    ((((((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right r9)

#print axioms blockm018
#print axioms Bounds.blockm018

def blockm019 (x : Raw K) :=
  x.z*x.f*1*x.y 30*x.y 23*x.z*(7/24)
    +x.z*x.f*1*x.y 27*x.y 26*x.z*(2/9)
    +x.z*x.f*x.d*x.y 30*x.y 30*x.y 29*x.z*(119/192)
    +x.z*(x.f^2)*x.y 27*(1/9)
    -x.z*x.f*1*x.y 30*x.y 30*x.y 25*x.z*(11/64)
    -x.z*x.f*1*x.y 30*x.y 29*x.y 26*x.z*(4/9)
    -x.z*x.f*1*x.y 30*x.y 28*x.y 27*x.z*(7/36)
    -x.z*x.f*x.d*x.y 30*x.y 27*x.z*(2/3)
    -x.z*(x.f^2)*x.y 30*x.y 29*(7/72)

theorem Bounds.blockm019 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (blockm019 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,_,_,s3,s4,_,s6⟩ := h.small
  have w0 := ((m0).extend h.posM s4).extend s0
  have w1 := ((m0).extend h.posM s4).extend s3
  have w2 := (m0).extend h.posM s6
  have r0 : v (11/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 64 (by decide) (by decide)
  have r1 : v (4/9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 9 (by decide) (by decide)
  have r2 : v (7/36:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 36 (by decide) (by decide)
  have r3 : v (7/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  have r4 : v (2/9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 9 (by decide) (by decide)
  have r5 : v (119/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 119 192 (by decide) (by decide)
  have r6 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r7 : v (7/72:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 72 (by decide) (by decide)
  have r8 : v (1/9:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 9 (by decide) (by decide)
  exact ((((((((((((w0).right (h.label 30)).right (h.label 23)).right h.z.le).right r3).add
    (((((w0).right (h.label 27)).right (h.label 26)).right h.z.le).right r4)).add
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r5)).add
    (((w2).right (h.label 27)).right r8)).sub
    ((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right r0)).sub
    ((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right r1)).sub
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right r2)).sub
    (((((w1).right (h.label 30)).right (h.label 27)).right h.z.le).right r6)).sub
    ((((w2).right (h.label 30)).right (h.label 29)).right r7)

#print axioms blockm019
#print axioms Bounds.blockm019

variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_m0 (k : Source x Y T V W P L) :
    m0 T V W P L+2*x.a*(-x.y 29/8)*x.f^2=
      blockm00 x+blockm01 x+blockm02 x+blockm03 x+blockm04 x+blockm05 x+blockm06 x+blockm07 x+blockm08 x+blockm09 x+blockm010 x+blockm011 x+blockm012 x+blockm013 x+blockm014 x+blockm015 x+blockm016 x+blockm017 x+blockm018 x+blockm019 x := by
  unfold m0 c0 d0
  rw [k.l6,k.solveP12,k.solveP13,k.solveP14,k.solveP15,k.solveP17,k.p9,k.solveT5,k.solveV2,k.solveV3,k.solveV4,k.solveV6,k.solveW2,k.solveW3,k.solveW4]
  unfold blockm00 blockm01 blockm02 blockm03 blockm04 blockm05 blockm06 blockm07 blockm08 blockm09 blockm010 blockm011 blockm012 blockm013 blockm014 blockm015 blockm016 blockm017 blockm018 blockm019
  ring

theorem Bounds.decays_m0 (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 3 (A*B) (m0 T V W P L+2*x.a*(-x.y 29/8)*x.f^2) := by
  rw [k.equation_m0]
  exact (((((((((((((((((((h.blockm00).add h.blockm01).add h.blockm02).add h.blockm03).add h.blockm04).add h.blockm05).add h.blockm06).add h.blockm07).add h.blockm08).add h.blockm09).add h.blockm010).add h.blockm011).add h.blockm012).add h.blockm013).add h.blockm014).add h.blockm015).add h.blockm016).add h.blockm017).add h.blockm018).add h.blockm019

#print axioms Source.equation_m0
#print axioms Bounds.decays_m0

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
