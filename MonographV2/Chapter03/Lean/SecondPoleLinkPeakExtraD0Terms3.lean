import SecondPoleLinkPeakExtraD0Terms1
import SecondPoleLinkPeakExtraHighFive

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockd06 (x : Raw K) :=
  x.b*(x.a^2)*1*1*x.y 28*x.y 28*(101)
    +x.b*(x.a^2)*1*1*x.y 24*(7)
    +x.b*(x.a^2)*x.a*1*x.y 30*x.y 28*x.z*(1039/6)
    +x.b*(x.a^2)*(x.a^2)*1*x.y 28*(255)
    +x.b*(x.a^2)*(x.a^2)*x.a*x.y 30*x.z*(467/2)
    +x.b*(x.a^2)*x.d*1*x.y 30*x.y 30*x.z*x.z*(1425/8)
    +x.b*(x.a^2)*x.d*x.d*(780)
    -x.b*(x.a^2)*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(1803/32)
    -x.b*(x.a^2)*1*1*x.y 30*x.y 26*x.z*x.z*(19/2)
    -x.b*(x.a^2)*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(10465/192)
    -x.b*(x.a^2)*x.a*1*x.y 26*x.z*(28/3)
    -x.b*(x.a^2)*x.a*x.d*x.y 30*x.z*(450)
    -x.b*(x.a^2)*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(375/32)
    -x.b*(x.a^2)*(x.a^2)*(x.a^2)*(214/3)
    -x.b*(x.a^2)*(x.a^2)*x.d*(740)
    -x.b*(x.a^2)*x.d*1*x.y 28*(570)
    -x.b*(x.a*x.f)*1*x.y 30*x.y 30*x.z*x.z*(75/8)

theorem Bounds.blockd06 (h : Bounds v μ A B x) :
    Decays v μ 3 B (blockd06 x) := by
  obtain ⟨d0,_,_,_,_,_,_,_,_⟩ := h.secondary
  obtain ⟨s0,s1,s2,s3,_,s5,_⟩ := h.small
  have w0 := (((d0).extend h.posB s2).extend s0).extend s0
  have w1 := (((d0).extend h.posB s2).extend s1).extend s0
  have w2 := (((d0).extend h.posB s2).extend s1).extend s3
  have w3 := (((d0).extend h.posB s2).extend s2).extend s0
  have w4 := (((d0).extend h.posB s2).extend s2).extend s1
  have w5 := (((d0).extend h.posB s2).extend s2).extend s2
  have w6 := (((d0).extend h.posB s2).extend s2).extend s3
  have w7 := (((d0).extend h.posB s2).extend s3).extend s0
  have w8 := (((d0).extend h.posB s2).extend s3).extend s3
  have w9 := ((d0).extend h.posB s5).extend s0
  have r0 : v (1803/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1803 32 (by decide) (by decide)
  have r1 : v (19/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 2 (by decide) (by decide)
  have r2 : v (101:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 101 (by decide)).le
  have r3 : v (7:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 7 (by decide)).le
  have r4 : v (10465/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10465 192 (by decide) (by decide)
  have r5 : v (1039/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1039 6 (by decide) (by decide)
  have r6 : v (28/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 28 3 (by decide) (by decide)
  have r7 : v (450:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 450 (by decide)).le
  have r8 : v (375/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 375 32 (by decide) (by decide)
  have r9 : v (255:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 255 (by decide)).le
  have r10 : v (467/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 467 2 (by decide) (by decide)
  have r11 : v (214/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 214 3 (by decide) (by decide)
  have r12 : v (740:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 740 (by decide)).le
  have r13 : v (1425/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1425 8 (by decide) (by decide)
  have r14 : v (570:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 570 (by decide)).le
  have r15 : v (780:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 780 (by decide)).le
  have r16 : v (75/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 75 8 (by decide) (by decide)
  exact (((((((((((((((((((w0).right (h.label 28)).right (h.label 28)).right r2).add
    (((w0).right (h.label 24)).right r3)).add
    (((((w1).right (h.label 30)).right (h.label 28)).right h.z.le).right r5)).add
    (((w3).right (h.label 28)).right r9)).add
    ((((w4).right (h.label 30)).right h.z.le).right r10)).add
    ((((((w7).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r13)).add
    ((w8).right r15)).sub
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r0)).sub
    ((((((w0).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r1)).sub
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r4)).sub
    ((((w1).right (h.label 26)).right h.z.le).right r6)).sub
    ((((w2).right (h.label 30)).right h.z.le).right r7)).sub
    ((((((w3).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r8)).sub
    ((w5).right r11)).sub
    ((w6).right r12)).sub
    (((w7).right (h.label 28)).right r14)).sub
    ((((((w9).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r16)

#print axioms blockd06
#print axioms Bounds.blockd06

def blockd07 (x : Raw K) :=
  x.b*(x.a*x.f)*1*x.y 28*(30)
    +x.b*(x.a*x.f)*x.a*x.y 30*x.z*(25)
    +x.b*(x.a*x.f)*(x.a^2)*(200/3)
    +x.b*x.d*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(299/32)
    +x.b*x.d*1*1*x.y 30*x.y 26*x.z*x.z*(5/4)
    +x.b*x.d*x.d*1*x.y 28*(45)
    +x.b*x.f*1*x.y 30*x.y 28*x.z*(7/12)
    +x.b*(x.f^2)*(5/3)
    +(x.f*x.z)*x.d*x.y 30*x.y 29*(7/12)
    -x.b*(x.a*x.f)*x.d*(80)
    -x.b*x.d*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(1425/1024)
    -x.b*x.d*1*1*x.y 28*x.y 28*(16)
    -x.b*x.d*1*1*x.y 24*(2)
    -x.b*x.d*x.d*1*x.y 30*x.y 30*x.z*x.z*(225/16)
    -x.b*x.d*x.d*x.d*(40)
    -x.b*x.f*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(35/192)
    -x.b*x.f*1*x.y 26*x.z*(2/3)

theorem Bounds.blockd07 (h : Bounds v μ A B x) :
    Decays v μ 3 B (blockd07 x) := by
  obtain ⟨d0,_,_,_,_,_,d6,_,_⟩ := h.secondary
  obtain ⟨s0,s1,s2,s3,s4,s5,s6⟩ := h.small
  have w0 := ((d0).extend h.posB s5).extend s0
  have w1 := ((d0).extend h.posB s5).extend s1
  have w2 := ((d0).extend h.posB s5).extend s2
  have w3 := ((d0).extend h.posB s5).extend s3
  have w4 := (((d0).extend h.posB s3).extend s0).extend s0
  have w5 := (((d0).extend h.posB s3).extend s3).extend s0
  have w6 := (((d0).extend h.posB s3).extend s3).extend s3
  have w7 := ((d0).extend h.posB s4).extend s0
  have w8 := (d0).extend h.posB s6
  have w9 := (d6).extend s3
  have r0 : v (30:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 30 (by decide)).le
  have r1 : v (25:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 25 (by decide)).le
  have r2 : v (200/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 200 3 (by decide) (by decide)
  have r3 : v (80:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 80 (by decide)).le
  have r4 : v (1425/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1425 1024 (by decide) (by decide)
  have r5 : v (299/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 299 32 (by decide) (by decide)
  have r6 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r7 : v (16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 16 (by decide)).le
  have r8 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r9 : v (225/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have r10 : v (45:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 45 (by decide)).le
  have r11 : v (40:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 40 (by decide)).le
  have r12 : v (35/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 192 (by decide) (by decide)
  have r13 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r14 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r15 : v (5/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  exact ((((((((((((((((((w0).right (h.label 28)).right r0).add
    ((((w1).right (h.label 30)).right h.z.le).right r1)).add
    ((w2).right r2)).add
    (((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r5)).add
    ((((((w4).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r6)).add
    (((w5).right (h.label 28)).right r10)).add
    (((((w7).right (h.label 30)).right (h.label 28)).right h.z.le).right r13)).add
    ((w8).right r15)).add
    ((((w9).right (h.label 30)).right (h.label 29)).right r13)).sub
    ((w3).right r3)).sub
    ((((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r4)).sub
    ((((w4).right (h.label 28)).right (h.label 28)).right r7)).sub
    (((w4).right (h.label 24)).right r8)).sub
    ((((((w5).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r9)).sub
    ((w6).right r11)).sub
    ((((((((w7).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r12)).sub
    ((((w7).right (h.label 26)).right h.z.le).right r14)

#print axioms blockd07
#print axioms Bounds.blockd07

def blockd08 (x : Raw K) :=
  x.g*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(125/1024)
    +x.g*1*1*x.y 30*x.y 26*x.z*x.z*(5/12)
    +x.g*1*1*x.y 28*x.y 28*(2/3)
    +x.g*x.a*1*x.y 30*x.y 28*x.z*(5/6)
    +x.g*(x.a^2)*1*x.y 28*(2)
    +x.g*(x.a^2)*x.a*x.y 30*x.z*(2)
    +x.g*x.d*1*x.y 30*x.y 30*x.z*x.z*(21/32)
    -(x.f*x.z)*x.d*x.y 27*(2/3)
    -x.g*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(61/96)
    -x.g*1*1*x.y 24*(2/3)
    -x.g*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(25/96)
    -x.g*x.a*1*x.y 26*x.z*(2/3)
    -x.g*x.a*x.d*x.y 30*x.z*(1/2)
    -x.g*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(5/8)
    -x.g*(x.a^2)*(x.a^2)*(4/3)
    -x.g*(x.a^2)*x.d*(6)
    -x.g*x.d*1*x.y 28*(2)

theorem Bounds.blockd08 (h : Bounds v μ A B x) :
    Decays v μ 3 B (blockd08 x) := by
  obtain ⟨_,d1,_,_,_,_,d6,_,_⟩ := h.secondary
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (d6).extend s3
  have w1 := ((d1).extend h.posB s0).extend s0
  have w2 := ((d1).extend h.posB s1).extend s0
  have w3 := ((d1).extend h.posB s1).extend s3
  have w4 := ((d1).extend h.posB s2).extend s0
  have w5 := ((d1).extend h.posB s2).extend s1
  have w6 := ((d1).extend h.posB s2).extend s2
  have w7 := ((d1).extend h.posB s2).extend s3
  have w8 := ((d1).extend h.posB s3).extend s0
  have r0 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r1 : v (125/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 125 1024 (by decide) (by decide)
  have r2 : v (61/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 61 96 (by decide) (by decide)
  have r3 : v (5/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 12 (by decide) (by decide)
  have r4 : v (25/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 96 (by decide) (by decide)
  have r5 : v (5/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 6 (by decide) (by decide)
  have r6 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r7 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have r8 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r9 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r10 : v (6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have r11 : v (21/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  exact (((((((((((((((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r1).add
    ((((((w1).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r3)).add
    ((((w1).right (h.label 28)).right (h.label 28)).right r0)).add
    (((((w2).right (h.label 30)).right (h.label 28)).right h.z.le).right r5)).add
    (((w4).right (h.label 28)).right r8)).add
    ((((w5).right (h.label 30)).right h.z.le).right r8)).add
    ((((((w8).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r11)).sub
    (((w0).right (h.label 27)).right r0)).sub
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r2)).sub
    (((w1).right (h.label 24)).right r0)).sub
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r4)).sub
    ((((w2).right (h.label 26)).right h.z.le).right r0)).sub
    ((((w3).right (h.label 30)).right h.z.le).right r6)).sub
    ((((((w4).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r7)).sub
    ((w6).right r9)).sub
    ((w7).right r10)).sub
    (((w8).right (h.label 28)).right r8)

#print axioms blockd08
#print axioms Bounds.blockd08

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockd09 (x : Raw K) :=
  x.g*x.d*x.d*(2)
    +x.z*1*1*x.y 22*x.y 30*x.y 29*x.z*(43/48)
    +x.z*1*1*x.y 21*x.y 30*x.y 30*x.z*(15/32)
    +x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*x.z*(970627/3145728)
    +x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*x.z*(355/1024)
    +x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*x.z*(4535/3072)
    +x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*x.z*(1211/768)
    +x.z*1*1*x.y 30*x.y 30*x.y 29*x.y 28*x.y 28*x.z*(1351/512)
    -x.z*1*1*x.y 22*x.y 27*x.z*(2/3)
    -x.z*1*1*x.y 19*x.y 30*x.z*(3/8)
    -x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*x.z*(10735/32768)
    -x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*x.z*(175945/98304)
    -x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 23*x.z*x.z*x.z*(595/1536)
    -x.z*1*1*x.y 30*x.y 30*x.y 29*x.y 24*x.z*(1873/1536)
    -x.z*1*1*x.y 30*x.y 30*x.y 28*x.y 25*x.z*(251/192)
    -x.z*1*1*x.y 30*x.y 30*x.y 27*x.y 26*x.z*x.z*x.z*(59/48)
    -x.z*1*1*x.y 30*x.y 29*x.y 28*x.y 26*x.z*(283/96)

theorem Bounds.blockd09 (h : Bounds v μ A B x) :
    Decays v μ 3 B (blockd09 x) := by
  obtain ⟨_,d1,_,_,_,d5,_,_,_⟩ := h.secondary
  obtain ⟨s0,_,_,s3,_,_,_⟩ := h.small
  have w0 := ((d1).extend h.posB s3).extend s3
  have w1 := ((d5).extend s0).extend s0
  have r0 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r1 : v (43/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 43 48 (by decide) (by decide)
  have r2 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r3 : v (15/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 32 (by decide) (by decide)
  have r4 : v (3/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  have r5 : v (970627/3145728:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 970627 3145728 (by decide) (by decide)
  have r6 : v (10735/32768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10735 32768 (by decide) (by decide)
  have r7 : v (175945/98304:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 175945 98304 (by decide) (by decide)
  have r8 : v (355/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 355 1024 (by decide) (by decide)
  have r9 : v (4535/3072:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4535 3072 (by decide) (by decide)
  have r10 : v (1211/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1211 768 (by decide) (by decide)
  have r11 : v (595/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 595 1536 (by decide) (by decide)
  have r12 : v (1351/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1351 512 (by decide) (by decide)
  have r13 : v (1873/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1873 1536 (by decide) (by decide)
  have r14 : v (251/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 251 192 (by decide) (by decide)
  have r15 : v (59/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 59 48 (by decide) (by decide)
  have r16 : v (283/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 283 96 (by decide) (by decide)
  exact (((((((((((((((((w0).right r0).add
    ((((((w1).right (h.label 22)).right (h.label 30)).right (h.label 29)).right h.z.le).right r1)).add
    ((((((w1).right (h.label 21)).right (h.label 30)).right (h.label 30)).right h.z.le).right r3)).add
    ((((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r5)).add
    ((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right h.z.le).right h.z.le).right r8)).add
    ((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right r9)).add
    ((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r10)).add
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right h.z.le).right r12)).sub
    (((((w1).right (h.label 22)).right (h.label 27)).right h.z.le).right r2)).sub
    (((((w1).right (h.label 19)).right (h.label 30)).right h.z.le).right r4)).sub
    (((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r6)).sub
    (((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right r7)).sub
    (((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 23)).right h.z.le).right h.z.le).right h.z.le).right r11)).sub
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 24)).right h.z.le).right r13)).sub
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 25)).right h.z.le).right r14)).sub
    (((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right r15)).sub
    (((((((w1).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 26)).right h.z.le).right r16)

#print axioms blockd09
#print axioms Bounds.blockd09

def blockd010 (x : Raw K) :=
  x.z*1*1*x.y 30*x.y 28*x.y 23*x.z*(13/12)
    +x.z*1*1*x.y 30*x.y 27*x.y 24*x.z*(11/12)
    +x.z*1*1*x.y 30*x.y 26*x.y 25*x.z*(11/12)
    +x.z*1*1*x.y 29*x.y 26*x.y 26*x.z*(13/24)
    +x.z*1*1*x.y 28*x.y 27*x.y 26*x.z*(4/3)
    +x.z*x.d*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*(6209/24576)
    +x.z*x.d*1*x.y 30*x.y 30*x.y 25*x.z*(15/64)
    +x.z*x.d*1*x.y 30*x.y 29*x.y 26*x.z*(101/96)
    +x.z*x.d*1*x.y 30*x.y 28*x.y 27*x.z*(7/12)
    +x.z*x.d*x.d*x.y 30*x.y 27*x.z*(5/8)
    -x.z*1*1*x.y 30*x.y 28*x.y 28*x.y 27*x.z*(19/12)
    -x.z*1*1*x.y 26*x.y 23*x.z*(2/3)
    -x.z*x.d*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*(103/384)
    -x.z*x.d*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*(581/768)
    -x.z*x.d*1*x.y 30*x.y 23*x.z*(1/2)
    -x.z*x.d*1*x.y 27*x.y 26*x.z*(2/3)
    -x.z*x.d*x.d*x.y 30*x.y 30*x.y 29*x.z*(77/128)

theorem Bounds.blockd010 (h : Bounds v μ A B x) :
    Decays v μ 3 B (blockd010 x) := by
  obtain ⟨_,_,_,_,_,d5,_,_,_⟩ := h.secondary
  obtain ⟨s0,_,_,s3,_,_,_⟩ := h.small
  have w0 := ((d5).extend s0).extend s0
  have w1 := ((d5).extend s3).extend s0
  have w2 := ((d5).extend s3).extend s3
  have r0 : v (19/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 12 (by decide) (by decide)
  have r1 : v (13/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13 12 (by decide) (by decide)
  have r2 : v (11/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 12 (by decide) (by decide)
  have r3 : v (13/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13 24 (by decide) (by decide)
  have r4 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r5 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r6 : v (6209/24576:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 6209 24576 (by decide) (by decide)
  have r7 : v (103/384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 103 384 (by decide) (by decide)
  have r8 : v (581/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 581 768 (by decide) (by decide)
  have r9 : v (15/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 64 (by decide) (by decide)
  have r10 : v (101/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 101 96 (by decide) (by decide)
  have r11 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r12 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r13 : v (77/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 77 128 (by decide) (by decide)
  have r14 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  exact (((((((((((((((((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 23)).right h.z.le).right r1).add
    ((((((w0).right (h.label 30)).right (h.label 27)).right (h.label 24)).right h.z.le).right r2)).add
    ((((((w0).right (h.label 30)).right (h.label 26)).right (h.label 25)).right h.z.le).right r2)).add
    ((((((w0).right (h.label 29)).right (h.label 26)).right (h.label 26)).right h.z.le).right r3)).add
    ((((((w0).right (h.label 28)).right (h.label 27)).right (h.label 26)).right h.z.le).right r4)).add
    ((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right r6)).add
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right r9)).add
    ((((((w1).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right r10)).add
    ((((((w1).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right r11)).add
    (((((w2).right (h.label 30)).right (h.label 27)).right h.z.le).right r14)).sub
    (((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 28)).right (h.label 27)).right h.z.le).right r0)).sub
    (((((w0).right (h.label 26)).right (h.label 23)).right h.z.le).right r5)).sub
    (((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r7)).sub
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right r8)).sub
    (((((w1).right (h.label 30)).right (h.label 23)).right h.z.le).right r12)).sub
    (((((w1).right (h.label 27)).right (h.label 26)).right h.z.le).right r5)).sub
    ((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r13)

#print axioms blockd010
#print axioms Bounds.blockd010

def blockd011 (x : Raw K) :=
  x.z*x.f*x.y 30*x.y 30*x.y 27*x.z*x.z*(9/64)
    +x.z*x.f*x.y 30*x.y 29*x.y 28*(7/32)
    +x.z*x.f*x.y 23*(1/3)
    -x.z*x.f*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(203/1536)
    -x.z*x.f*x.y 30*x.y 25*(1/4)
    -x.z*x.f*x.y 29*x.y 26*(1/4)

theorem Bounds.blockd011 (h : Bounds v μ A B x) :
    Decays v μ 3 B (blockd011 x) := by
  obtain ⟨_,_,_,_,_,d5,_,_,_⟩ := h.secondary
  obtain ⟨_,_,_,_,s4,_,_⟩ := h.small
  have w0 := (d5).extend s4
  have r0 : v (203/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 203 1536 (by decide) (by decide)
  have r1 : v (9/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 64 (by decide) (by decide)
  have r2 : v (7/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 32 (by decide) (by decide)
  have r3 : v (1/4:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 4 (by decide) (by decide)
  have r4 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  exact (((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r1).add
    (((((w0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r2)).add
    (((w0).right (h.label 23)).right r4)).sub
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r0)).sub
    ((((w0).right (h.label 30)).right (h.label 25)).right r3)).sub
    ((((w0).right (h.label 29)).right (h.label 26)).right r3)

#print axioms blockd011
#print axioms Bounds.blockd011

variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_d0 (k : Source x Y T V W P L) :
    d0 V P-(-x.y 29/8)*x.f^2/3=
      blockd00 x+blockd01 x+blockd02 x+blockd03 x+blockd04 x+blockd05 x+blockd06 x+blockd07 x+blockd08 x+blockd09 x+blockd010 x+blockd011 x := by
  unfold d0
  rw [k.solveP12,k.solveP15,k.p9,k.solveV3,k.solveV6]
  unfold blockd00 blockd01 blockd02 blockd03 blockd04 blockd05 blockd06 blockd07 blockd08 blockd09 blockd010 blockd011
  ring

theorem Bounds.decays_d0 (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 3 B (d0 V P-(-x.y 29/8)*x.f^2/3) := by
  rw [k.equation_d0]
  exact (((((((((((h.blockd00).add h.blockd01).add h.blockd02).add h.blockd03).add h.blockd04).add h.blockd05).add h.blockd06).add h.blockd07).add h.blockd08).add h.blockd09).add h.blockd010).add h.blockd011

#print axioms Source.equation_d0
#print axioms Bounds.decays_d0

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
