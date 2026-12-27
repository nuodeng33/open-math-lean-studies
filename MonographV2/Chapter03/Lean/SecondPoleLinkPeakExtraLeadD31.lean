import SecondPoleLinkPeakExtraFinalView1
import SecondPoleLinkPeakExtraMixed
import SecondPoleLinkPeakExtraCross
import SecondPoleLinkPeakExtraHighThree

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 5700000
set_option maxRecDepth 23000
open Final
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}
def pieceD30 (x : Raw K) :=
  x.a*1*x.y 29*x.y 28*x.y 28*(7/8)
    +x.a*1*x.y 29*x.y 24*(9/8)
    +x.a*x.d*x.y 25*(6)
    +(x.a^3)*1*x.y 29*x.y 28*(35/8)
    +(x.a^3)*1*x.y 25*(15/2)
    +(x.a*x.b)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(5985/1024)
    +(x.a*x.b)*1*1*x.y 28*x.y 28*(85)
    +(x.a*x.b)*1*1*x.y 24*(14)
    +(x.a*x.b)*x.a*1*x.y 30*x.y 28*x.z*(1285/8)
    -x.a*1*x.y 21*(3/2)
    -x.a*1*x.y 28*x.y 25
    -x.a*x.d*x.y 29*x.y 28*(21/4)
    -(x.a^3)*(x.a^2)*x.y 29*(45/4)
    -(x.a^3)*x.d*x.y 29*(30)
    -(x.a*x.b)*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(89/2)
    -(x.a*x.b)*1*1*x.y 30*x.y 26*x.z*x.z*(47/4)
    -(x.a*x.b)*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(6275/128)

theorem Bounds.pieceD30 (h : Bounds v μ A B x) :
    Decays v μ 2 (A*B) (pieceD30 x) := by
  obtain ⟨_,m1,_,_,_,_,m6,_,m8,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (m8).extend h.posM s0
  have w1 := (m8).extend h.posM s3
  have w2 := (m6).extend h.posM s0
  have w3 := (m6).extend h.posM s2
  have w4 := (m6).extend h.posM s3
  have w5 := ((m1).extend h.posM s0).extend s0
  have w6 := ((m1).extend h.posM s1).extend s0
  have r0 : v (3/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have r1 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have r2 : v (9/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 8 (by decide) (by decide)
  have r3 : v (21/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 4 (by decide) (by decide)
  have r4 : v (6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have r5 : v (35/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 8 (by decide) (by decide)
  have r6 : v (15/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 2 (by decide) (by decide)
  have r7 : v (45/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 45 4 (by decide) (by decide)
  have r8 : v (30:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 30 (by decide)).le
  have r9 : v (5985/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5985 1024 (by decide) (by decide)
  have r10 : v (89/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 89 2 (by decide) (by decide)
  have r11 : v (47/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 47 4 (by decide) (by decide)
  have r12 : v (85:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 85 (by decide)).le
  have r13 : v (14:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 14 (by decide)).le
  have r14 : v (6275/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 6275 128 (by decide) (by decide)
  have r15 : v (1285/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1285 8 (by decide) (by decide)
  exact ((((((((((((((((((((w0).right (h.label 29)).right (h.label 28)).right (h.label 28)).right r1).add
    ((((w0).right (h.label 29)).right (h.label 24)).right r2)).add
    (((w1).right (h.label 25)).right r4)).add
    ((((w2).right (h.label 29)).right (h.label 28)).right r5)).add
    (((w2).right (h.label 25)).right r6)).add
    ((((((((((w5).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r9)).add
    ((((w5).right (h.label 28)).right (h.label 28)).right r12)).add
    (((w5).right (h.label 24)).right r13)).add
    (((((w6).right (h.label 30)).right (h.label 28)).right h.z.le).right r15)).sub
    (((w0).right (h.label 21)).right r0)).sub
    (((w0).right (h.label 28)).right (h.label 25))).sub
    ((((w1).right (h.label 29)).right (h.label 28)).right r3)).sub
    (((w3).right (h.label 29)).right r7)).sub
    (((w4).right (h.label 29)).right r8)).sub
    (((((((w5).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r10)).sub
    ((((((w5).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r11)).sub
    ((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r14)

#print axioms pieceD30
#print axioms Bounds.pieceD30

def pieceD31 (x : Raw K) :=
  (x.a*x.b)*x.a*1*x.y 26*x.z*(1/2)
    +(x.a*x.b)*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(15/2)
    +(x.a*x.b)*(x.a^2)*1*x.y 28*(226)
    +(x.a*x.b)*(x.a^2)*x.a*x.y 30*x.z*(879/4)
    +(x.a*x.b)*(x.a*x.f)*(66)
    +(x.a*x.b)*x.d*1*x.y 30*x.y 30*x.z*x.z*(2439/16)
    +(x.a*x.b)*x.d*x.d*(696)
    +(x.a*x.b)*x.f*x.y 30*x.z*(41/4)
    +(x.a*x.g)*1*x.y 28*(6)
    +(x.a*x.g)*x.a*x.y 30*x.z*(45/8)
    -(x.a*x.b)*x.a*x.d*x.y 30*x.z*(444)
    -(x.a*x.b)*(x.a^2)*(x.a^2)*(692)
    -(x.a*x.b)*(x.a^2)*x.d*(708)
    -(x.a*x.b)*x.d*1*x.y 28*(501)
    -(x.a*x.g)*1*x.y 30*x.y 30*x.z*x.z*(27/16)
    -(x.a*x.g)*(x.a^2)*(18)
    -(x.a*x.g)*x.d*(18)

theorem Bounds.pieceD31 (h : Bounds v μ A B x) :
    Decays v μ 2 (A*B) (pieceD31 x) := by
  obtain ⟨_,m1,_,m3,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,s4,s5,_⟩ := h.small
  have w0 := ((m1).extend h.posM s1).extend s0
  have w1 := ((m1).extend h.posM s1).extend s3
  have w2 := ((m1).extend h.posM s2).extend s0
  have w3 := ((m1).extend h.posM s2).extend s1
  have w4 := ((m1).extend h.posM s2).extend s2
  have w5 := ((m1).extend h.posM s2).extend s3
  have w6 := (m1).extend h.posM s5
  have w7 := ((m1).extend h.posM s3).extend s0
  have w8 := ((m1).extend h.posM s3).extend s3
  have w9 := (m1).extend h.posM s4
  have w10 := (m3).extend h.posM s0
  have w11 := (m3).extend h.posM s1
  have w12 := (m3).extend h.posM s2
  have w13 := (m3).extend h.posM s3
  have r0 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r1 : v (444:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 444 (by decide)).le
  have r2 : v (15/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 2 (by decide) (by decide)
  have r3 : v (226:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 226 (by decide)).le
  have r4 : v (879/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 879 4 (by decide) (by decide)
  have r5 : v (692:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 692 (by decide)).le
  have r6 : v (708:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 708 (by decide)).le
  have r7 : v (66:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 66 (by decide)).le
  have r8 : v (2439/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2439 16 (by decide) (by decide)
  have r9 : v (501:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 501 (by decide)).le
  have r10 : v (696:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 696 (by decide)).le
  have r11 : v (41/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 41 4 (by decide) (by decide)
  have r12 : v (27/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 16 (by decide) (by decide)
  have r13 : v (6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have r14 : v (45/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 45 8 (by decide) (by decide)
  have r15 : v (18:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 18 (by decide)).le
  exact (((((((((((((((((((w0).right (h.label 26)).right h.z.le).right r0).add
    ((((((w2).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r2)).add
    (((w2).right (h.label 28)).right r3)).add
    ((((w3).right (h.label 30)).right h.z.le).right r4)).add
    ((w6).right r7)).add
    ((((((w7).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r8)).add
    ((w8).right r10)).add
    ((((w9).right (h.label 30)).right h.z.le).right r11)).add
    (((w10).right (h.label 28)).right r13)).add
    ((((w11).right (h.label 30)).right h.z.le).right r14)).sub
    ((((w1).right (h.label 30)).right h.z.le).right r1)).sub
    ((w4).right r5)).sub
    ((w5).right r6)).sub
    (((w7).right (h.label 28)).right r9)).sub
    ((((((w10).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r12)).sub
    ((w12).right r15)).sub
    ((w13).right r15)

#print axioms pieceD31
#print axioms Bounds.pieceD31

def pieceD32 (x : Raw K) :=
  (x.b*x.f)*1*x.y 28*(6)
    +(x.b*x.z)*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(63/16384)
    +(x.b*x.z)*1*x.y 30*x.y 28*x.y 28*(7/8)
    +(x.b*x.z)*1*x.y 30*x.y 24*(9/8)
    +(x.b*x.z)*x.d*x.y 30*x.y 30*x.y 30*x.z*x.z*(105/64)
    +(x.b*x.z)*x.d*x.y 26*(6)
    +x.e*1*x.y 30*x.y 30*x.z*x.z*(27/64)
    +x.e*(x.a^2)*(9/2)
    -(x.b*x.f)*1*x.y 30*x.y 30*x.z*x.z*(27/16)
    -(x.b*x.f)*x.d*(18)
    -(x.b*x.z)*1*x.y 22*(3/2)
    -(x.b*x.z)*1*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*(119/512)
    -(x.b*x.z)*1*x.y 30*x.y 30*x.y 26*x.z*x.z*(45/128)
    -(x.b*x.z)*1*x.y 28*x.y 26
    -(x.b*x.z)*x.d*x.y 30*x.y 28*(21/4)
    -x.e*1*x.y 28*(3/2)
    -x.e*x.a*x.y 30*x.z*(27/16)

theorem Bounds.pieceD32 (h : Bounds v μ A B x) :
    Decays v μ 2 (A*B) (pieceD32 x) := by
  obtain ⟨_,_,m2,_,_,m5,_,_,_,_,m10,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (m2).extend h.posM s0
  have w1 := (m2).extend h.posM s3
  have w2 := (m10).extend s0
  have w3 := (m10).extend s3
  have w4 := (m5).extend h.posM s0
  have w5 := (m5).extend h.posM s1
  have w6 := (m5).extend h.posM s2
  have r0 : v (27/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 16 (by decide) (by decide)
  have r1 : v (6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have r2 : v (18:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 18 (by decide)).le
  have r3 : v (3/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have r4 : v (63/16384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 63 16384 (by decide) (by decide)
  have r5 : v (119/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 119 512 (by decide) (by decide)
  have r6 : v (45/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 45 128 (by decide) (by decide)
  have r7 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have r8 : v (9/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 8 (by decide) (by decide)
  have r9 : v (105/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 105 64 (by decide) (by decide)
  have r10 : v (21/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 4 (by decide) (by decide)
  have r11 : v (27/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 64 (by decide) (by decide)
  have r12 : v (9/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 2 (by decide) (by decide)
  exact ((((((((((((((((((w0).right (h.label 28)).right r1).add
    (((((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r4)).add
    (((((w2).right (h.label 30)).right (h.label 28)).right (h.label 28)).right r7)).add
    ((((w2).right (h.label 30)).right (h.label 24)).right r8)).add
    (((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r9)).add
    (((w3).right (h.label 26)).right r1)).add
    ((((((w4).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r11)).add
    ((w6).right r12)).sub
    ((((((w0).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r0)).sub
    ((w1).right r2)).sub
    (((w2).right (h.label 22)).right r3)).sub
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r5)).sub
    (((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r6)).sub
    (((w2).right (h.label 28)).right (h.label 26))).sub
    ((((w3).right (h.label 30)).right (h.label 28)).right r10)).sub
    (((w4).right (h.label 28)).right r3)).sub
    ((((w5).right (h.label 30)).right h.z.le).right r0)

#print axioms pieceD32
#print axioms Bounds.pieceD32

def pieceD33 (x : Raw K) :=
  x.e*x.d*(9/2)
    +(x.g*x.z)*x.y 30*x.y 30*x.y 30*x.z*x.z*(1/512)
    +x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*(77/32768)
    +x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*(7/4096)
    +x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*(27/256)
    +x.z*1*1*x.y 30*x.y 29*x.y 28*x.y 28*(7/192)
    +x.z*1*1*x.y 30*x.y 29*x.y 24*(7/24)
    +x.z*1*1*x.y 30*x.y 27*x.y 26*x.z*x.z*(5/24)
    +x.z*1*1*x.y 28*x.y 28*x.y 27*(1/3)
    +x.z*1*1*x.y 28*x.y 23*(1/2)
    -x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*(77/6144)
    -x.z*1*1*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*(59/768)
    -x.z*1*1*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*(41/384)
    -x.z*1*1*x.y 30*x.y 30*x.y 23*x.z*x.z*(9/64)
    -x.z*1*1*x.y 30*x.y 28*x.y 25*(3/8)
    -x.z*1*1*x.y 29*x.y 28*x.y 26*(3/8)
    -x.z*1*1*x.y 27*x.y 24*(1/3)

theorem Bounds.pieceD33 (h : Bounds v μ A B x) :
    Decays v μ 2 (A*B) (pieceD33 x) := by
  obtain ⟨m0,_,_,_,_,m5,_,_,_,_,_,m11⟩ := h.paired
  obtain ⟨s0,_,_,s3,_,_,_⟩ := h.small
  have w0 := (m5).extend h.posM s3
  have w1 := m11
  have w2 := ((m0).extend h.posM s0).extend s0
  have r0 : v (9/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 2 (by decide) (by decide)
  have r1 : v (1/512:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 512 (by decide) (by decide)
  have r2 : v (77/32768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 77 32768 (by decide) (by decide)
  have r3 : v (7/4096:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4096 (by decide) (by decide)
  have r4 : v (77/6144:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 77 6144 (by decide) (by decide)
  have r5 : v (27/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 256 (by decide) (by decide)
  have r6 : v (59/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 59 768 (by decide) (by decide)
  have r7 : v (41/384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 41 384 (by decide) (by decide)
  have r8 : v (9/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 64 (by decide) (by decide)
  have r9 : v (7/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 192 (by decide) (by decide)
  have r10 : v (7/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  have r11 : v (3/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  have r12 : v (5/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 24 (by decide) (by decide)
  have r13 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r14 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  exact (((((((((((((((((w0).right r0).add
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r1)).add
    ((((((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r2)).add
    (((((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r3)).add
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right h.z.le).right r5)).add
    ((((((w2).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right r9)).add
    (((((w2).right (h.label 30)).right (h.label 29)).right (h.label 24)).right r10)).add
    (((((((w2).right (h.label 30)).right (h.label 27)).right (h.label 26)).right h.z.le).right h.z.le).right r12)).add
    (((((w2).right (h.label 28)).right (h.label 28)).right (h.label 27)).right r13)).add
    ((((w2).right (h.label 28)).right (h.label 23)).right r14)).sub
    (((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right h.z.le).right r4)).sub
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right h.z.le).right r6)).sub
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right h.z.le).right r7)).sub
    (((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 23)).right h.z.le).right h.z.le).right r8)).sub
    (((((w2).right (h.label 30)).right (h.label 28)).right (h.label 25)).right r11)).sub
    (((((w2).right (h.label 29)).right (h.label 28)).right (h.label 26)).right r11)).sub
    ((((w2).right (h.label 27)).right (h.label 24)).right r13)

#print axioms pieceD33
#print axioms Bounds.pieceD33


end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 5700000
set_option maxRecDepth 23000
open Final
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}
def pieceD34 (x : Raw K) :=
  x.z*x.a*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*(209/768)
    +x.z*x.a*1*x.y 30*x.y 28*x.y 27*x.z*(2/3)
    +x.z*x.a*1*x.y 30*x.y 23*x.z*(3/2)
    +x.z*x.a*1*x.y 27*x.y 26*x.z*(2/3)
    +x.z*x.a*x.d*x.y 30*x.y 30*x.y 29*x.z*(413/64)
    +x.z*(x.a^2)*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(413/512)
    +x.z*(x.a^2)*1*x.y 30*x.y 25*(3/8)
    +x.z*(x.a^2)*1*x.y 29*x.y 26*(15/8)
    +x.z*(x.a^2)*1*x.y 28*x.y 27*(11/2)
    -x.z*x.a*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*(13279/49152)
    -x.z*x.a*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*(35/1536)
    -x.z*x.a*1*x.y 30*x.y 30*x.y 25*x.z*(81/128)
    -x.z*x.a*1*x.y 30*x.y 29*x.y 26*x.z*(355/192)
    -x.z*x.a*x.d*x.y 30*x.y 27*x.z*(7)
    -x.z*(x.a^2)*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(17/16)
    -x.z*(x.a^2)*1*x.y 30*x.y 29*x.y 28*(77/16)
    -x.z*(x.a^2)*1*x.y 23*(3)

theorem Bounds.pieceD34 (h : Bounds v μ A B x) :
    Decays v μ 2 (A*B) (pieceD34 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := ((m0).extend h.posM s1).extend s0
  have w1 := ((m0).extend h.posM s1).extend s3
  have w2 := ((m0).extend h.posM s2).extend s0
  have r0 : v (13279/49152:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13279 49152 (by decide) (by decide)
  have r1 : v (209/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 209 768 (by decide) (by decide)
  have r2 : v (35/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 1536 (by decide) (by decide)
  have r3 : v (81/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 81 128 (by decide) (by decide)
  have r4 : v (355/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 355 192 (by decide) (by decide)
  have r5 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r6 : v (3/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have r7 : v (413/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 413 64 (by decide) (by decide)
  have r8 : v (7:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 7 (by decide)).le
  have r9 : v (413/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 413 512 (by decide) (by decide)
  have r10 : v (17/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 17 16 (by decide) (by decide)
  have r11 : v (77/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 77 16 (by decide) (by decide)
  have r12 : v (3/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  have r13 : v (15/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 8 (by decide) (by decide)
  have r14 : v (11/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 2 (by decide) (by decide)
  have r15 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  exact ((((((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r1).add
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right r5)).add
    (((((w0).right (h.label 30)).right (h.label 23)).right h.z.le).right r6)).add
    (((((w0).right (h.label 27)).right (h.label 26)).right h.z.le).right r5)).add
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r7)).add
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r9)).add
    ((((w2).right (h.label 30)).right (h.label 25)).right r12)).add
    ((((w2).right (h.label 29)).right (h.label 26)).right r13)).add
    ((((w2).right (h.label 28)).right (h.label 27)).right r14)).sub
    ((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right r0)).sub
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right r2)).sub
    ((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right r3)).sub
    ((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right r4)).sub
    (((((w1).right (h.label 30)).right (h.label 27)).right h.z.le).right r8)).sub
    (((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r10)).sub
    (((((w2).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r11)).sub
    (((w2).right (h.label 23)).right r15)

#print axioms pieceD34
#print axioms Bounds.pieceD34

def pieceD35 (x : Raw K) :=
  x.z*(x.a^2)*(x.a^2)*x.y 30*x.y 29*(64/3)
    +x.z*(x.a^2)*x.d*x.y 30*x.y 29*(147/16)
    +x.z*(x.a*x.f)*x.y 27
    +x.z*x.d*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(63/1024)
    +x.z*x.d*1*x.y 30*x.y 29*x.y 28*(49/64)
    +x.z*x.d*1*x.y 30*x.y 25*(9/8)
    +x.z*x.d*1*x.y 29*x.y 26*(9/8)
    +x.z*x.d*x.d*x.y 27*(4)
    -x.z*(x.a^2)*x.a*x.y 30*x.y 30*x.y 29*x.z*(67/128)
    -x.z*(x.a^2)*x.a*x.y 30*x.y 27*x.z*(11/4)
    -x.z*(x.a^2)*(x.a^2)*x.y 27*(41/3)
    -x.z*(x.a^2)*x.d*x.y 27*(21/2)
    -x.z*(x.a*x.f)*x.y 30*x.y 29*(7/8)
    -x.z*x.d*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(3/128)
    -x.z*x.d*1*x.y 28*x.y 27*(2)
    -x.z*x.d*1*x.y 23*(3/2)
    -x.z*x.d*x.d*x.y 30*x.y 29*(7/2)

theorem Bounds.pieceD35 (h : Bounds v μ A B x) :
    Decays v μ 2 (A*B) (pieceD35 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,s5,_⟩ := h.small
  have w0 := ((m0).extend h.posM s2).extend s1
  have w1 := ((m0).extend h.posM s2).extend s2
  have w2 := ((m0).extend h.posM s2).extend s3
  have w3 := (m0).extend h.posM s5
  have w4 := ((m0).extend h.posM s3).extend s0
  have w5 := ((m0).extend h.posM s3).extend s3
  have r0 : v (67/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 67 128 (by decide) (by decide)
  have r1 : v (11/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 4 (by decide) (by decide)
  have r2 : v (64/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 64 3 (by decide) (by decide)
  have r3 : v (41/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 41 3 (by decide) (by decide)
  have r4 : v (147/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 147 16 (by decide) (by decide)
  have r5 : v (21/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 2 (by decide) (by decide)
  have r6 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have r7 : v (63/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 63 1024 (by decide) (by decide)
  have r8 : v (3/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 128 (by decide) (by decide)
  have r9 : v (49/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 64 (by decide) (by decide)
  have r10 : v (9/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 8 (by decide) (by decide)
  have r11 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r12 : v (3/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have r13 : v (7/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 2 (by decide) (by decide)
  have r14 : v (4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 4 (by decide)).le
  exact (((((((((((((((((((w1).right (h.label 30)).right (h.label 29)).right r2).add
    ((((w2).right (h.label 30)).right (h.label 29)).right r4)).add
    ((w3).right (h.label 27))).add
    ((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r7)).add
    (((((w4).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r9)).add
    ((((w4).right (h.label 30)).right (h.label 25)).right r10)).add
    ((((w4).right (h.label 29)).right (h.label 26)).right r10)).add
    (((w5).right (h.label 27)).right r14)).sub
    ((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r0)).sub
    (((((w0).right (h.label 30)).right (h.label 27)).right h.z.le).right r1)).sub
    (((w1).right (h.label 27)).right r3)).sub
    (((w2).right (h.label 27)).right r5)).sub
    ((((w3).right (h.label 30)).right (h.label 29)).right r6)).sub
    (((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r8)).sub
    ((((w4).right (h.label 28)).right (h.label 27)).right r11)).sub
    (((w4).right (h.label 23)).right r12)).sub
    ((((w5).right (h.label 30)).right (h.label 29)).right r13)

#print axioms pieceD35
#print axioms Bounds.pieceD35

def pieceD36 (x : Raw K) :=
  x.z*x.f*x.y 30*x.y 27*x.z*(1/24)
    -x.z*x.f*x.y 30*x.y 30*x.y 29*x.z*(59/1536)

theorem Bounds.pieceD36 (h : Bounds v μ A B x) :
    Decays v μ 2 (A*B) (pieceD36 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨_,_,_,_,s4,_,_⟩ := h.small
  have w0 := (m0).extend h.posM s4
  have r0 : v (59/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 59 1536 (by decide) (by decide)
  have r1 : v (1/24:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 24 (by decide) (by decide)
  exact (((((w0).right (h.label 30)).right (h.label 27)).right h.z.le).right r1).sub
    ((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r0)

#print axioms pieceD36
#print axioms Bounds.pieceD36


section

variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_D3 (k : Source x Y T V W P L) :
    termD3 V W P L-(9/8*x.y 29*x.a^2*x.f)=
      pieceD30 x+pieceD31 x+pieceD32 x+pieceD33 x+pieceD34 x+pieceD35 x+pieceD36 x := by
  unfold termD3
  rw [k.solveL10,k.solveL11,k.l6,k.l7,k.solveL8,k.solveL9,k.p9,k.solveV2,k.solveV3,k.solveV5,k.solveW2,k.solveW3,k.solveW4]
  unfold pieceD30 pieceD31 pieceD32 pieceD33 pieceD34 pieceD35 pieceD36
  ring

theorem Bounds.decays_D3 (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 2 (A*B) (termD3 V W P L-(9/8*x.y 29*x.a^2*x.f)) := by
  rw [k.equation_D3]
  exact ((((((h.pieceD30).add h.pieceD31).add h.pieceD32).add h.pieceD33).add h.pieceD34).add h.pieceD35).add h.pieceD36

#print axioms Source.equation_D3
#print axioms Bounds.decays_D3

end

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
