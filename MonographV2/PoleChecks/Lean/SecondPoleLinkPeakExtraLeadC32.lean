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
def pieceC30 (x : Raw K) :=
  x.a*1*1*x.y 17
    +x.a*1*1*x.y 29*x.y 28*x.y 24*(41/12)
    +x.a*1*1*x.y 28*x.y 28*x.y 25*(4/3)
    +x.a*x.d*1*x.y 21*(6)
    +x.a*x.d*1*x.y 28*x.y 25*(2)
    +x.a*x.d*x.d*x.y 29*x.y 28*(63/8)
    +(x.a^3)*1*1*x.y 29*x.y 28*x.y 28*(53/8)
    +(x.a^3)*1*1*x.y 29*x.y 24*(33/8)
    -x.a*1*1*x.y 21*x.y 28*(3)
    -x.a*1*1*x.y 20*x.y 29*(5/8)
    -x.a*1*1*x.y 29*x.y 28*x.y 28*x.y 28*(7/6)
    -x.a*1*1*x.y 25*x.y 24*(4/3)
    -x.a*x.d*1*x.y 29*x.y 28*x.y 28*(7/4)
    -x.a*x.d*1*x.y 29*x.y 24*(9/2)
    -x.a*x.d*x.d*x.y 25*(9)
    -(x.a^3)*1*1*x.y 21*(8/3)
    -(x.a^3)*1*1*x.y 28*x.y 25

theorem Bounds.pieceC30 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC30 x) := by
  obtain ⟨_,_,_,_,_,_,m6,_,m8,_,_,_⟩ := h.paired
  obtain ⟨s0,_,_,s3,_,_,_⟩ := h.small
  have w0 := ((m8).extend h.posM s0).extend s0
  have w1 := ((m8).extend h.posM s3).extend s0
  have w2 := ((m8).extend h.posM s3).extend s3
  have w3 := ((m6).extend h.posM s0).extend s0
  have r0 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have r1 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have r2 : v (7/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 6 (by decide) (by decide)
  have r3 : v (41/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 41 12 (by decide) (by decide)
  have r4 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r5 : v (6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have r6 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have r7 : v (9/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 2 (by decide) (by decide)
  have r8 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r9 : v (63/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 63 8 (by decide) (by decide)
  have r10 : v (9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 9 (by decide)).le
  have r11 : v (8/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 8 3 (by decide) (by decide)
  have r12 : v (53/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 53 8 (by decide) (by decide)
  have r13 : v (33/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 33 8 (by decide) (by decide)
  exact (((((((((((((((((w0).right (h.label 17)).add
    (((((w0).right (h.label 29)).right (h.label 28)).right (h.label 24)).right r3)).add
    (((((w0).right (h.label 28)).right (h.label 28)).right (h.label 25)).right r4)).add
    (((w1).right (h.label 21)).right r5)).add
    ((((w1).right (h.label 28)).right (h.label 25)).right r8)).add
    ((((w2).right (h.label 29)).right (h.label 28)).right r9)).add
    (((((w3).right (h.label 29)).right (h.label 28)).right (h.label 28)).right r12)).add
    ((((w3).right (h.label 29)).right (h.label 24)).right r13)).sub
    ((((w0).right (h.label 21)).right (h.label 28)).right r0)).sub
    ((((w0).right (h.label 20)).right (h.label 29)).right r1)).sub
    ((((((w0).right (h.label 29)).right (h.label 28)).right (h.label 28)).right (h.label 28)).right r2)).sub
    ((((w0).right (h.label 25)).right (h.label 24)).right r4)).sub
    (((((w1).right (h.label 29)).right (h.label 28)).right (h.label 28)).right r6)).sub
    ((((w1).right (h.label 29)).right (h.label 24)).right r7)).sub
    (((w2).right (h.label 25)).right r10)).sub
    (((w3).right (h.label 21)).right r11)).sub
    (((w3).right (h.label 28)).right (h.label 25))

#print axioms pieceC30
#print axioms Bounds.pieceC30

def pieceC31 (x : Raw K) :=
  (x.a^3)*(x.a^2)*1*x.y 29*x.y 28*(125/8)
    +(x.a^3)*(x.a^2)*1*x.y 25*(2)
    +(x.a^3)*(x.a^2)*(x.a^2)*x.y 29*(7/12)
    +(x.a^3)*(x.a*x.f)*x.y 29*(25/6)
    +(x.a^3)*x.d*1*x.y 25*(26/3)
    +(x.a^3)*x.d*x.d*x.y 29*(95/2)
    +(x.a^2*x.f)*1*x.y 29*x.y 28*(11/4)
    +(x.a*x.b)*1*1*1*x.y 20*(6)
    +(x.a*x.b)*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*x.z*x.z*(41605/196608)
    +(x.a*x.b)*1*1*1*x.y 30*x.y 30*x.y 30*x.y 26*x.z*x.z*x.z*x.z*(1543/384)
    -(x.a^3)*(x.a^2)*x.d*x.y 29*(48)
    -(x.a^3)*x.d*1*x.y 29*x.y 28*(511/12)
    -(x.a^2*x.f)*1*x.y 25
    -(x.a^2*x.f)*x.d*x.y 29*(5)
    -(x.a*x.b)*1*1*1*x.y 22*x.y 30*x.z*x.z*(6)
    -(x.a*x.b)*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*x.z*x.z*(5885/6144)
    -(x.a*x.b)*1*1*1*x.y 30*x.y 30*x.y 28*x.y 28*x.z*x.z*(143/48)

theorem Bounds.pieceC31 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC31 x) := by
  obtain ⟨_,m1,_,_,_,_,m6,m7,_,_,_,_⟩ := h.paired
  obtain ⟨s0,_,s2,s3,_,s5,_⟩ := h.small
  have w0 := ((m6).extend h.posM s2).extend s0
  have w1 := ((m6).extend h.posM s2).extend s2
  have w2 := ((m6).extend h.posM s2).extend s3
  have w3 := (m6).extend h.posM s5
  have w4 := ((m6).extend h.posM s3).extend s0
  have w5 := ((m6).extend h.posM s3).extend s3
  have w6 := (m7).extend h.posM s0
  have w7 := (m7).extend h.posM s3
  have w8 := (((m1).extend h.posM s0).extend s0).extend s0
  have r0 : v (125/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 125 8 (by decide) (by decide)
  have r1 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r2 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r3 : v (48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 48 (by decide)).le
  have r4 : v (25/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 6 (by decide) (by decide)
  have r5 : v (511/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 511 12 (by decide) (by decide)
  have r6 : v (26/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 26 3 (by decide) (by decide)
  have r7 : v (95/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 95 2 (by decide) (by decide)
  have r8 : v (11/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 4 (by decide) (by decide)
  have r9 : v (5:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 5 (by decide)).le
  have r10 : v (6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have r11 : v (41605/196608:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 41605 196608 (by decide) (by decide)
  have r12 : v (5885/6144:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5885 6144 (by decide) (by decide)
  have r13 : v (1543/384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1543 384 (by decide) (by decide)
  have r14 : v (143/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 143 48 (by decide) (by decide)
  exact (((((((((((((((((((w0).right (h.label 29)).right (h.label 28)).right r0).add
    (((w0).right (h.label 25)).right r1)).add
    (((w1).right (h.label 29)).right r2)).add
    (((w3).right (h.label 29)).right r4)).add
    (((w4).right (h.label 25)).right r6)).add
    (((w5).right (h.label 29)).right r7)).add
    ((((w6).right (h.label 29)).right (h.label 28)).right r8)).add
    (((w8).right (h.label 20)).right r10)).add
    ((((((((((((((w8).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r11)).add
    ((((((((((w8).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r13)).sub
    (((w2).right (h.label 29)).right r3)).sub
    ((((w4).right (h.label 29)).right (h.label 28)).right r5)).sub
    ((w6).right (h.label 25))).sub
    (((w7).right (h.label 29)).right r9)).sub
    ((((((w8).right (h.label 22)).right (h.label 30)).right h.z.le).right h.z.le).right r10)).sub
    (((((((((((w8).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r12)).sub
    ((((((((w8).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 28)).right h.z.le).right h.z.le).right r14)

#print axioms pieceC31
#print axioms Bounds.pieceC31

def pieceC32 (x : Raw K) :=
  (x.a*x.b)*1*1*1*x.y 28*x.y 28*x.y 28*(14)
    +(x.a*x.b)*1*1*1*x.y 28*x.y 24*(34)
    +(x.a*x.b)*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*x.z*(39765/16384)
    +(x.a*x.b)*x.a*1*1*x.y 30*x.y 28*x.y 28*x.z*(495/8)
    +(x.a*x.b)*x.a*1*1*x.y 30*x.y 24*x.z*(315/8)
    +(x.a*x.b)*x.a*1*1*x.y 28*x.y 26*x.z*(15)
    +(x.a*x.b)*x.a*x.d*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(4605/32)
    +(x.a*x.b)*x.a*x.d*x.d*x.y 30*x.z*(1305/2)
    -(x.a*x.b)*1*1*1*x.y 30*x.y 30*x.y 24*x.z*x.z*(225/32)
    -(x.a*x.b)*1*1*1*x.y 30*x.y 28*x.y 26*x.z*x.z*(55/3)
    -(x.a*x.b)*1*1*1*x.y 26*x.y 26*x.z*x.z*(8/3)
    -(x.a*x.b)*x.a*1*1*x.y 22*x.z*(10)
    -(x.a*x.b)*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*x.z*(6401/256)
    -(x.a*x.b)*x.a*1*1*x.y 30*x.y 30*x.y 26*x.z*x.z*x.z*(501/16)
    -(x.a*x.b)*x.a*x.d*1*x.y 30*x.y 28*x.z*(1827/4)
    -(x.a*x.b)*x.a*x.d*1*x.y 26*x.z*(18)
    -(x.a*x.b)*(x.a^2)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(455/512)

theorem Bounds.pieceC32 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC32 x) := by
  obtain ⟨_,m1,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (((m1).extend h.posM s0).extend s0).extend s0
  have w1 := (((m1).extend h.posM s1).extend s0).extend s0
  have w2 := (((m1).extend h.posM s1).extend s3).extend s0
  have w3 := (((m1).extend h.posM s1).extend s3).extend s3
  have w4 := (((m1).extend h.posM s2).extend s0).extend s0
  have r0 : v (225/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 225 32 (by decide) (by decide)
  have r1 : v (55/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 55 3 (by decide) (by decide)
  have r2 : v (14:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 14 (by decide)).le
  have r3 : v (34:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 34 (by decide)).le
  have r4 : v (8/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 8 3 (by decide) (by decide)
  have r5 : v (10:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 10 (by decide)).le
  have r6 : v (39765/16384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 39765 16384 (by decide) (by decide)
  have r7 : v (6401/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 6401 256 (by decide) (by decide)
  have r8 : v (501/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 501 16 (by decide) (by decide)
  have r9 : v (495/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 495 8 (by decide) (by decide)
  have r10 : v (315/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 315 8 (by decide) (by decide)
  have r11 : v (15:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 15 (by decide)).le
  have r12 : v (4605/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4605 32 (by decide) (by decide)
  have r13 : v (1827/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1827 4 (by decide) (by decide)
  have r14 : v (18:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 18 (by decide)).le
  have r15 : v (1305/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1305 2 (by decide) (by decide)
  have r16 : v (455/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 455 512 (by decide) (by decide)
  exact ((((((((((((((((((((w0).right (h.label 28)).right (h.label 28)).right (h.label 28)).right r2).add
    ((((w0).right (h.label 28)).right (h.label 24)).right r3)).add
    ((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r6)).add
    ((((((w1).right (h.label 30)).right (h.label 28)).right (h.label 28)).right h.z.le).right r9)).add
    (((((w1).right (h.label 30)).right (h.label 24)).right h.z.le).right r10)).add
    (((((w1).right (h.label 28)).right (h.label 26)).right h.z.le).right r11)).add
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r12)).add
    ((((w3).right (h.label 30)).right h.z.le).right r15)).sub
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 24)).right h.z.le).right h.z.le).right r0)).sub
    (((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 26)).right h.z.le).right h.z.le).right r1)).sub
    ((((((w0).right (h.label 26)).right (h.label 26)).right h.z.le).right h.z.le).right r4)).sub
    ((((w1).right (h.label 22)).right h.z.le).right r5)).sub
    (((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right r7)).sub
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right r8)).sub
    (((((w2).right (h.label 30)).right (h.label 28)).right h.z.le).right r13)).sub
    ((((w2).right (h.label 26)).right h.z.le).right r14)).sub
    ((((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r16)

#print axioms pieceC32
#print axioms Bounds.pieceC32

def pieceC33 (x : Raw K) :=
  (x.a*x.b)*(x.a^2)*1*1*x.y 28*x.y 28*(1022/3)
    +(x.a*x.b)*(x.a^2)*1*1*x.y 24*(244/3)
    +(x.a*x.b)*(x.a^2)*x.a*1*x.y 30*x.y 28*x.z*(15179/24)
    +(x.a*x.b)*(x.a^2)*x.a*1*x.y 26*x.z*(148/3)
    +(x.a*x.b)*(x.a^2)*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(2871/16)
    +(x.a*x.b)*(x.a^2)*(x.a^2)*1*x.y 28*(406)
    +(x.a*x.b)*(x.a^2)*(x.a^2)*x.a*x.y 30*x.z*(1435/4)
    +(x.a*x.b)*(x.a^2)*x.d*1*x.y 30*x.y 30*x.z*x.z*(3225/8)
    +(x.a*x.b)*(x.a^2)*x.d*x.d*(2880)
    -(x.a*x.b)*(x.a^2)*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(1205/12)
    -(x.a*x.b)*(x.a^2)*1*1*x.y 30*x.y 26*x.z*x.z*(287/6)
    -(x.a*x.b)*(x.a^2)*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(129665/768)
    -(x.a*x.b)*(x.a^2)*x.a*x.d*x.y 30*x.z*(1860)
    -(x.a*x.b)*(x.a^2)*(x.a^2)*(x.a^2)*(320/3)
    -(x.a*x.b)*(x.a^2)*(x.a^2)*x.d*(1188)
    -(x.a*x.b)*(x.a^2)*x.d*1*x.y 28*(2060)
    -(x.a*x.b)*(x.a*x.f)*1*x.y 30*x.y 30*x.z*x.z*(235/8)

theorem Bounds.pieceC33 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC33 x) := by
  obtain ⟨_,m1,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,s5,_⟩ := h.small
  have w0 := (((m1).extend h.posM s2).extend s0).extend s0
  have w1 := (((m1).extend h.posM s2).extend s1).extend s0
  have w2 := (((m1).extend h.posM s2).extend s1).extend s3
  have w3 := (((m1).extend h.posM s2).extend s2).extend s0
  have w4 := (((m1).extend h.posM s2).extend s2).extend s1
  have w5 := (((m1).extend h.posM s2).extend s2).extend s2
  have w6 := (((m1).extend h.posM s2).extend s2).extend s3
  have w7 := (((m1).extend h.posM s2).extend s3).extend s0
  have w8 := (((m1).extend h.posM s2).extend s3).extend s3
  have w9 := ((m1).extend h.posM s5).extend s0
  have r0 : v (1205/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1205 12 (by decide) (by decide)
  have r1 : v (287/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 287 6 (by decide) (by decide)
  have r2 : v (1022/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1022 3 (by decide) (by decide)
  have r3 : v (244/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 244 3 (by decide) (by decide)
  have r4 : v (129665/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 129665 768 (by decide) (by decide)
  have r5 : v (15179/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15179 24 (by decide) (by decide)
  have r6 : v (148/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 148 3 (by decide) (by decide)
  have r7 : v (1860:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 1860 (by decide)).le
  have r8 : v (2871/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2871 16 (by decide) (by decide)
  have r9 : v (406:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 406 (by decide)).le
  have r10 : v (1435/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1435 4 (by decide) (by decide)
  have r11 : v (320/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 320 3 (by decide) (by decide)
  have r12 : v (1188:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 1188 (by decide)).le
  have r13 : v (3225/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3225 8 (by decide) (by decide)
  have r14 : v (2060:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2060 (by decide)).le
  have r15 : v (2880:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2880 (by decide)).le
  have r16 : v (235/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 235 8 (by decide) (by decide)
  exact (((((((((((((((((((w0).right (h.label 28)).right (h.label 28)).right r2).add
    (((w0).right (h.label 24)).right r3)).add
    (((((w1).right (h.label 30)).right (h.label 28)).right h.z.le).right r5)).add
    ((((w1).right (h.label 26)).right h.z.le).right r6)).add
    ((((((w3).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r8)).add
    (((w3).right (h.label 28)).right r9)).add
    ((((w4).right (h.label 30)).right h.z.le).right r10)).add
    ((((((w7).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r13)).add
    ((w8).right r15)).sub
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r0)).sub
    ((((((w0).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r1)).sub
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r4)).sub
    ((((w2).right (h.label 30)).right h.z.le).right r7)).sub
    ((w5).right r11)).sub
    ((w6).right r12)).sub
    (((w7).right (h.label 28)).right r14)).sub
    ((((((w9).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r16)

#print axioms pieceC33
#print axioms Bounds.pieceC33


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
def pieceC34 (x : Raw K) :=
  (x.a*x.b)*(x.a*x.f)*1*x.y 28*(124)
    +(x.a*x.b)*(x.a*x.f)*x.a*x.y 30*x.z*(119)
    +(x.a*x.b)*(x.a*x.f)*(x.a^2)*(352/3)
    +(x.a*x.b)*x.d*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(75)
    +(x.a*x.b)*x.d*1*1*x.y 30*x.y 26*x.z*x.z*(297/4)
    +(x.a*x.b)*x.d*x.d*1*x.y 28*(630)
    +(x.a*x.b)*x.f*1*x.y 30*x.y 28*x.z*(185/12)
    +(x.a*x.b)*(x.f^2)*(28/3)
    -(x.a*x.b)*(x.a*x.f)*x.d*(342)
    -(x.a*x.b)*x.d*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(7185/1024)
    -(x.a*x.b)*x.d*1*1*x.y 28*x.y 28*(186)
    -(x.a*x.b)*x.d*1*1*x.y 24*(102)
    -(x.a*x.b)*x.d*x.d*1*x.y 30*x.y 30*x.z*x.z*(1575/8)
    -(x.a*x.b)*x.d*x.d*x.d*(600)
    -(x.a*x.b)*x.f*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(925/192)
    -(x.a*x.b)*x.f*1*x.y 26*x.z*(4/3)
    -(x.a*x.b)*x.f*x.d*x.y 30*x.z*(77/2)

theorem Bounds.pieceC34 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC34 x) := by
  obtain ⟨_,m1,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,s4,s5,s6⟩ := h.small
  have w0 := ((m1).extend h.posM s5).extend s0
  have w1 := ((m1).extend h.posM s5).extend s1
  have w2 := ((m1).extend h.posM s5).extend s2
  have w3 := ((m1).extend h.posM s5).extend s3
  have w4 := (((m1).extend h.posM s3).extend s0).extend s0
  have w5 := (((m1).extend h.posM s3).extend s3).extend s0
  have w6 := (((m1).extend h.posM s3).extend s3).extend s3
  have w7 := ((m1).extend h.posM s4).extend s0
  have w8 := ((m1).extend h.posM s4).extend s3
  have w9 := (m1).extend h.posM s6
  have r0 : v (124:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 124 (by decide)).le
  have r1 : v (119:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 119 (by decide)).le
  have r2 : v (352/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 352 3 (by decide) (by decide)
  have r3 : v (342:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 342 (by decide)).le
  have r4 : v (7185/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7185 1024 (by decide) (by decide)
  have r5 : v (75:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 75 (by decide)).le
  have r6 : v (297/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 297 4 (by decide) (by decide)
  have r7 : v (186:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 186 (by decide)).le
  have r8 : v (102:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 102 (by decide)).le
  have r9 : v (1575/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1575 8 (by decide) (by decide)
  have r10 : v (630:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 630 (by decide)).le
  have r11 : v (600:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 600 (by decide)).le
  have r12 : v (925/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 925 192 (by decide) (by decide)
  have r13 : v (185/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 185 12 (by decide) (by decide)
  have r14 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r15 : v (77/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 77 2 (by decide) (by decide)
  have r16 : v (28/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 28 3 (by decide) (by decide)
  exact ((((((((((((((((((w0).right (h.label 28)).right r0).add
    ((((w1).right (h.label 30)).right h.z.le).right r1)).add
    ((w2).right r2)).add
    (((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r5)).add
    ((((((w4).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r6)).add
    (((w5).right (h.label 28)).right r10)).add
    (((((w7).right (h.label 30)).right (h.label 28)).right h.z.le).right r13)).add
    ((w9).right r16)).sub
    ((w3).right r3)).sub
    ((((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r4)).sub
    ((((w4).right (h.label 28)).right (h.label 28)).right r7)).sub
    (((w4).right (h.label 24)).right r8)).sub
    ((((((w5).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r9)).sub
    ((w6).right r11)).sub
    ((((((((w7).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r12)).sub
    ((((w7).right (h.label 26)).right h.z.le).right r14)).sub
    ((((w8).right (h.label 30)).right h.z.le).right r15)

#print axioms pieceC34
#print axioms Bounds.pieceC34

def pieceC35 (x : Raw K) :=
  (x.a*x.g)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(5/768)
    +(x.a*x.g)*1*1*x.y 28*x.y 28*(10/3)
    +(x.a*x.g)*1*1*x.y 24*(8/3)
    +(x.a*x.g)*x.a*1*x.y 30*x.y 28*x.z*(31/4)
    +(x.a*x.g)*x.a*1*x.y 26*x.z
    +(x.a*x.g)*(x.a^2)*1*x.y 28*(52/3)
    +(x.a*x.g)*(x.a^2)*x.a*x.y 30*x.z*(89/6)
    +(x.a*x.g)*(x.a*x.f)*(4)
    +(x.a*x.g)*x.d*1*x.y 30*x.y 30*x.z*x.z*(237/32)
    +(x.a*x.g)*x.d*x.d*(34)
    -(x.a*x.g)*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(11/12)
    -(x.a*x.g)*1*1*x.y 30*x.y 26*x.z*x.z*(2)
    -(x.a*x.g)*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(155/64)
    -(x.a*x.g)*x.a*x.d*x.y 30*x.z*(47/2)
    -(x.a*x.g)*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(5/4)
    -(x.a*x.g)*(x.a^2)*x.d*(146/3)
    -(x.a*x.g)*x.d*1*x.y 28*(24)

theorem Bounds.pieceC35 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC35 x) := by
  obtain ⟨_,_,_,m3,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,s5,_⟩ := h.small
  have w0 := ((m3).extend h.posM s0).extend s0
  have w1 := ((m3).extend h.posM s1).extend s0
  have w2 := ((m3).extend h.posM s1).extend s3
  have w3 := ((m3).extend h.posM s2).extend s0
  have w4 := ((m3).extend h.posM s2).extend s1
  have w5 := ((m3).extend h.posM s2).extend s3
  have w6 := (m3).extend h.posM s5
  have w7 := ((m3).extend h.posM s3).extend s0
  have w8 := ((m3).extend h.posM s3).extend s3
  have r0 : v (5/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 768 (by decide) (by decide)
  have r1 : v (11/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 12 (by decide) (by decide)
  have r2 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r3 : v (10/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10 3 (by decide) (by decide)
  have r4 : v (8/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 8 3 (by decide) (by decide)
  have r5 : v (155/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 155 64 (by decide) (by decide)
  have r6 : v (31/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 31 4 (by decide) (by decide)
  have r7 : v (47/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 47 2 (by decide) (by decide)
  have r8 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r9 : v (52/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 52 3 (by decide) (by decide)
  have r10 : v (89/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 89 6 (by decide) (by decide)
  have r11 : v (146/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 146 3 (by decide) (by decide)
  have r12 : v (4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 4 (by decide)).le
  have r13 : v (237/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 237 32 (by decide) (by decide)
  have r14 : v (24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 24 (by decide)).le
  have r15 : v (34:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 34 (by decide)).le
  exact (((((((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r0).add
    ((((w0).right (h.label 28)).right (h.label 28)).right r3)).add
    (((w0).right (h.label 24)).right r4)).add
    (((((w1).right (h.label 30)).right (h.label 28)).right h.z.le).right r6)).add
    (((w1).right (h.label 26)).right h.z.le)).add
    (((w3).right (h.label 28)).right r9)).add
    ((((w4).right (h.label 30)).right h.z.le).right r10)).add
    ((w6).right r12)).add
    ((((((w7).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r13)).add
    ((w8).right r15)).sub
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r1)).sub
    ((((((w0).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r2)).sub
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r5)).sub
    ((((w2).right (h.label 30)).right h.z.le).right r7)).sub
    ((((((w3).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r8)).sub
    ((w5).right r11)).sub
    (((w7).right (h.label 28)).right r14)

#print axioms pieceC35
#print axioms Bounds.pieceC35

def pieceC36 (x : Raw K) :=
  (x.a*x.g)*x.f*x.y 30*x.z
    +(x.b*x.f)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(15/512)
    +(x.b*x.f)*1*1*x.y 28*x.y 28*(10/3)
    +(x.b*x.f)*1*1*x.y 24*(8/3)
    +(x.b*x.f)*x.d*1*x.y 30*x.y 30*x.z*x.z*(237/32)
    +(x.b*x.f)*x.d*x.d*(34)
    +(x.b*x.f)*x.f*x.y 30*x.z*(3/8)
    +(x.b*x.z)*1*1*x.y 22*x.y 30*x.y 30*x.z*x.z*(41/32)
    +(x.b*x.z)*1*1*x.y 18
    +(x.b*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*x.z*x.z*(132891/1048576)
    +(x.b*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 26*x.z*x.z*x.z*x.z*(1529/1536)
    -(x.b*x.f)*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(95/96)
    -(x.b*x.f)*1*1*x.y 30*x.y 26*x.z*x.z*(23/12)
    -(x.b*x.f)*x.d*1*x.y 28*(24)
    -(x.b*x.z)*1*1*x.y 22*x.y 28*(3)
    -(x.b*x.z)*1*1*x.y 20*x.y 30*(5/8)
    -(x.b*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*x.z*x.z*(95165/98304)

theorem Bounds.pieceC36 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC36 x) := by
  obtain ⟨_,_,m2,m3,_,_,_,_,_,_,m10,_⟩ := h.paired
  obtain ⟨s0,_,_,s3,s4,_,_⟩ := h.small
  have w0 := (m3).extend h.posM s4
  have w1 := ((m2).extend h.posM s0).extend s0
  have w2 := ((m2).extend h.posM s3).extend s0
  have w3 := ((m2).extend h.posM s3).extend s3
  have w4 := (m2).extend h.posM s4
  have w5 := ((m10).extend s0).extend s0
  have r0 : v (15/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 512 (by decide) (by decide)
  have r1 : v (95/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 95 96 (by decide) (by decide)
  have r2 : v (23/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 12 (by decide) (by decide)
  have r3 : v (10/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10 3 (by decide) (by decide)
  have r4 : v (8/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 8 3 (by decide) (by decide)
  have r5 : v (237/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 237 32 (by decide) (by decide)
  have r6 : v (24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 24 (by decide)).le
  have r7 : v (34:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 34 (by decide)).le
  have r8 : v (3/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  have r9 : v (41/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 41 32 (by decide) (by decide)
  have r10 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have r11 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have r12 : v (132891/1048576:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 132891 1048576 (by decide) (by decide)
  have r13 : v (95165/98304:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 95165 98304 (by decide) (by decide)
  have r14 : v (1529/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1529 1536 (by decide) (by decide)
  exact ((((((((((((((((((w0).right (h.label 30)).right h.z.le).add
    ((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r0)).add
    ((((w1).right (h.label 28)).right (h.label 28)).right r3)).add
    (((w1).right (h.label 24)).right r4)).add
    ((((((w2).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r5)).add
    ((w3).right r7)).add
    ((((w4).right (h.label 30)).right h.z.le).right r8)).add
    (((((((w5).right (h.label 22)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r9)).add
    ((w5).right (h.label 18))).add
    (((((((((((((((w5).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r12)).add
    (((((((((((w5).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r14)).sub
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r1)).sub
    ((((((w1).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r2)).sub
    (((w2).right (h.label 28)).right r6)).sub
    ((((w5).right (h.label 22)).right (h.label 28)).right r10)).sub
    ((((w5).right (h.label 20)).right (h.label 30)).right r11)).sub
    ((((((((((((w5).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r13)

#print axioms pieceC36
#print axioms Bounds.pieceC36

def pieceC37 (x : Raw K) :=
  (x.b*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 28*x.y 28*x.z*x.z*(1099/512)
    +(x.b*x.z)*1*1*x.y 30*x.y 28*x.y 24*(41/12)
    +(x.b*x.z)*1*1*x.y 30*x.y 26*x.y 26*x.z*x.z*(23/24)
    +(x.b*x.z)*1*1*x.y 28*x.y 28*x.y 26*(4/3)
    +(x.b*x.z)*x.d*1*x.y 22*(6)
    +(x.b*x.z)*x.d*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(231/2048)
    +(x.b*x.z)*x.d*1*x.y 30*x.y 30*x.y 26*x.z*x.z*(15/8)
    +(x.b*x.z)*x.d*1*x.y 28*x.y 26*(2)
    +(x.b*x.z)*x.d*x.d*x.y 30*x.y 28*(63/8)
    -(x.b*x.z)*1*1*x.y 30*x.y 30*x.y 30*x.y 24*x.z*x.z*(1871/1536)
    -(x.b*x.z)*1*1*x.y 30*x.y 30*x.y 28*x.y 26*x.z*x.z*(223/64)
    -(x.b*x.z)*1*1*x.y 30*x.y 28*x.y 28*x.y 28*(7/6)
    -(x.b*x.z)*1*1*x.y 26*x.y 24*(4/3)
    -(x.b*x.z)*x.d*1*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*(7/256)
    -(x.b*x.z)*x.d*1*x.y 30*x.y 28*x.y 28*(7/4)
    -(x.b*x.z)*x.d*1*x.y 30*x.y 24*(9/2)
    -(x.b*x.z)*x.d*x.d*x.y 30*x.y 30*x.y 30*x.z*x.z*(315/128)

theorem Bounds.pieceC37 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC37 x) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m10,_⟩ := h.paired
  obtain ⟨s0,_,_,s3,_,_,_⟩ := h.small
  have w0 := ((m10).extend s0).extend s0
  have w1 := ((m10).extend s3).extend s0
  have w2 := ((m10).extend s3).extend s3
  have r0 : v (1099/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1099 512 (by decide) (by decide)
  have r1 : v (1871/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1871 1536 (by decide) (by decide)
  have r2 : v (223/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 223 64 (by decide) (by decide)
  have r3 : v (7/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 6 (by decide) (by decide)
  have r4 : v (41/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 41 12 (by decide) (by decide)
  have r5 : v (23/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 24 (by decide) (by decide)
  have r6 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r7 : v (6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have r8 : v (231/2048:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 231 2048 (by decide) (by decide)
  have r9 : v (7/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 256 (by decide) (by decide)
  have r10 : v (15/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 8 (by decide) (by decide)
  have r11 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have r12 : v (9/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 2 (by decide) (by decide)
  have r13 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r14 : v (315/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 315 128 (by decide) (by decide)
  have r15 : v (63/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 63 8 (by decide) (by decide)
  exact ((((((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 28)).right h.z.le).right h.z.le).right r0).add
    (((((w0).right (h.label 30)).right (h.label 28)).right (h.label 24)).right r4)).add
    (((((((w0).right (h.label 30)).right (h.label 26)).right (h.label 26)).right h.z.le).right h.z.le).right r5)).add
    (((((w0).right (h.label 28)).right (h.label 28)).right (h.label 26)).right r6)).add
    (((w1).right (h.label 22)).right r7)).add
    (((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r8)).add
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r10)).add
    ((((w1).right (h.label 28)).right (h.label 26)).right r13)).add
    ((((w2).right (h.label 30)).right (h.label 28)).right r15)).sub
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 24)).right h.z.le).right h.z.le).right r1)).sub
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 26)).right h.z.le).right h.z.le).right r2)).sub
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 28)).right (h.label 28)).right r3)).sub
    ((((w0).right (h.label 26)).right (h.label 24)).right r6)).sub
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r9)).sub
    (((((w1).right (h.label 30)).right (h.label 28)).right (h.label 28)).right r11)).sub
    ((((w1).right (h.label 30)).right (h.label 24)).right r12)).sub
    (((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r14)

#print axioms pieceC37
#print axioms Bounds.pieceC37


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
def pieceC38 (x : Raw K) :=
  x.e*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(1201/12288)
    +x.e*1*1*x.y 30*x.y 26*x.z*x.z*(17/24)
    +x.e*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(105/256)
    +x.e*x.a*x.d*x.y 30*x.z*(13/4)
    +x.e*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(17/8)
    +x.e*(x.a^2)*x.d*(24)
    +x.e*x.d*1*x.y 28*(2)
    -(x.b*x.z)*x.d*x.d*x.y 26*(9)
    -x.e*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(71/192)
    -x.e*1*1*x.y 24
    -x.e*x.a*1*x.y 30*x.y 28*x.z*(5/4)
    -x.e*(x.a^2)*1*x.y 28*(9)
    -x.e*(x.a^2)*x.a*x.y 30*x.z*(91/12)
    -x.e*(x.a^2)*(x.a^2)*(3)
    -x.e*(x.a*x.f)*(2)
    -x.e*x.d*1*x.y 30*x.y 30*x.z*x.z*(21/32)
    -x.e*x.d*x.d*(3)

theorem Bounds.pieceC38 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC38 x) := by
  obtain ⟨_,_,_,_,_,m5,_,_,_,_,m10,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,s5,_⟩ := h.small
  have w0 := ((m10).extend s3).extend s3
  have w1 := ((m5).extend h.posM s0).extend s0
  have w2 := ((m5).extend h.posM s1).extend s0
  have w3 := ((m5).extend h.posM s1).extend s3
  have w4 := ((m5).extend h.posM s2).extend s0
  have w5 := ((m5).extend h.posM s2).extend s1
  have w6 := ((m5).extend h.posM s2).extend s2
  have w7 := ((m5).extend h.posM s2).extend s3
  have w8 := (m5).extend h.posM s5
  have w9 := ((m5).extend h.posM s3).extend s0
  have w10 := ((m5).extend h.posM s3).extend s3
  have r0 : v (9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 9 (by decide)).le
  have r1 : v (1201/12288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1201 12288 (by decide) (by decide)
  have r2 : v (71/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 71 192 (by decide) (by decide)
  have r3 : v (17/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 17 24 (by decide) (by decide)
  have r4 : v (105/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 105 256 (by decide) (by decide)
  have r5 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r6 : v (13/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13 4 (by decide) (by decide)
  have r7 : v (17/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 17 8 (by decide) (by decide)
  have r8 : v (91/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 91 12 (by decide) (by decide)
  have r9 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have r10 : v (24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 24 (by decide)).le
  have r11 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r12 : v (21/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  exact (((((((((((((((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r1).add
    ((((((w1).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r3)).add
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r4)).add
    ((((w3).right (h.label 30)).right h.z.le).right r6)).add
    ((((((w4).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r7)).add
    ((w7).right r10)).add
    (((w9).right (h.label 28)).right r11)).sub
    (((w0).right (h.label 26)).right r0)).sub
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r2)).sub
    ((w1).right (h.label 24))).sub
    (((((w2).right (h.label 30)).right (h.label 28)).right h.z.le).right r5)).sub
    (((w4).right (h.label 28)).right r0)).sub
    ((((w5).right (h.label 30)).right h.z.le).right r8)).sub
    ((w6).right r9)).sub
    ((w8).right r11)).sub
    ((((((w9).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r12)).sub
    ((w10).right r9)

#print axioms pieceC38
#print axioms Bounds.pieceC38

def pieceC39 (x : Raw K) :=
  x.f*1*x.y 29*x.y 24*(1/4)
    +x.f*x.d*x.y 25*(2/3)
    +(x.f*x.g)*1*x.y 28*(2/3)
    +(x.g*x.z)*1*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*(49/768)
    +(x.g*x.z)*1*x.y 30*x.y 24*(1/4)
    +(x.g*x.z)*x.d*x.y 30*x.y 30*x.y 30*x.z*x.z*(35/192)
    +(x.g*x.z)*x.d*x.y 26*(2/3)
    +x.z*1*1*1*x.y 22*x.y 30*x.y 30*x.y 29*x.z*x.z*(805/768)
    -x.e*x.f*x.y 30*x.z*(1/6)
    -x.f*1*x.y 21*(1/3)
    -x.f*x.d*x.y 29*x.y 28*(7/12)
    -(x.f*x.g)*1*x.y 30*x.y 30*x.z*x.z*(3/16)
    -(x.f*x.g)*x.d*(2)
    -(x.g*x.z)*1*x.y 22*(1/3)
    -(x.g*x.z)*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(133/8192)
    -(x.g*x.z)*1*x.y 30*x.y 30*x.y 26*x.z*x.z*(9/64)
    -(x.g*x.z)*x.d*x.y 30*x.y 28*(7/12)

theorem Bounds.pieceC39 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC39 x) := by
  obtain ⟨m0,_,_,_,m4,m5,_,_,_,m9,_,m11⟩ := h.paired
  obtain ⟨s0,_,_,s3,s4,_,_⟩ := h.small
  have w0 := (m5).extend h.posM s4
  have w1 := (m9).extend h.posM s0
  have w2 := (m9).extend h.posM s3
  have w3 := (m4).extend h.posM s0
  have w4 := (m4).extend h.posM s3
  have w5 := (m11).extend s0
  have w6 := (m11).extend s3
  have w7 := (((m0).extend h.posM s0).extend s0).extend s0
  have r0 : v (1/6:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 6 (by decide) (by decide)
  have r1 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r2 : v (1/4:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 4 (by decide) (by decide)
  have r3 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r4 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r5 : v (3/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 16 (by decide) (by decide)
  have r6 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r7 : v (133/8192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 133 8192 (by decide) (by decide)
  have r8 : v (49/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 768 (by decide) (by decide)
  have r9 : v (9/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 64 (by decide) (by decide)
  have r10 : v (35/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 192 (by decide) (by decide)
  have r11 : v (805/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 805 768 (by decide) (by decide)
  exact (((((((((((((((((((w1).right (h.label 29)).right (h.label 24)).right r2).add
    (((w2).right (h.label 25)).right r4)).add
    (((w3).right (h.label 28)).right r4)).add
    ((((((((w5).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r8)).add
    ((((w5).right (h.label 30)).right (h.label 24)).right r2)).add
    (((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r10)).add
    (((w6).right (h.label 26)).right r4)).add
    ((((((((w7).right (h.label 22)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r11)).sub
    ((((w0).right (h.label 30)).right h.z.le).right r0)).sub
    (((w1).right (h.label 21)).right r1)).sub
    ((((w2).right (h.label 29)).right (h.label 28)).right r3)).sub
    ((((((w3).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r5)).sub
    ((w4).right r6)).sub
    (((w5).right (h.label 22)).right r1)).sub
    (((((((((((w5).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r7)).sub
    (((((((w5).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r9)).sub
    ((((w6).right (h.label 30)).right (h.label 28)).right r3)

#print axioms pieceC39
#print axioms Bounds.pieceC39

def pieceC310 (x : Raw K) :=
  x.z*1*1*1*x.y 22*x.y 25*(2/3)
    +x.z*1*1*1*x.y 21*x.y 30*x.y 30*x.y 30*x.z*x.z*(185/768)
    +x.z*1*1*1*x.y 21*x.y 26*(2/3)
    +x.z*1*1*1*x.y 20*x.y 27*(2/3)
    +x.z*1*1*1*x.y 18*x.y 29*(1/2)
    +x.z*1*1*1*x.y 17*x.y 30*(1/2)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*x.z*x.z*(484009/2359296)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*x.z*x.z*(3905/16384)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*x.z*x.z*(217019/147456)
    -x.z*1*1*1*x.y 22*x.y 30*x.y 27*x.z*x.z
    -x.z*1*1*1*x.y 22*x.y 29*x.y 28*(7/12)
    -x.z*1*1*1*x.y 21*x.y 30*x.y 28*(7/12)
    -x.z*1*1*1*x.y 20*x.y 30*x.y 29*(43/48)
    -x.z*1*1*1*x.y 19*x.y 30*x.y 30*x.z*x.z*(3/16)
    -x.z*1*1*1*x.y 15
    -x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*x.z*x.z*(130205/589824)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*x.z*x.z*(741979/589824)

theorem Bounds.pieceC310 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC310 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,_,_,_,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s0).extend s0).extend s0
  have r0 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r1 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r2 : v (185/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 185 768 (by decide) (by decide)
  have r3 : v (43/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 43 48 (by decide) (by decide)
  have r4 : v (3/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 16 (by decide) (by decide)
  have r5 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r6 : v (484009/2359296:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 484009 2359296 (by decide) (by decide)
  have r7 : v (130205/589824:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 130205 589824 (by decide) (by decide)
  have r8 : v (741979/589824:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 741979 589824 (by decide) (by decide)
  have r9 : v (3905/16384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3905 16384 (by decide) (by decide)
  have r10 : v (217019/147456:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 217019 147456 (by decide) (by decide)
  exact (((((((((((((((((((w0).right (h.label 22)).right (h.label 25)).right r1).add
    ((((((((w0).right (h.label 21)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r2)).add
    ((((w0).right (h.label 21)).right (h.label 26)).right r1)).add
    ((((w0).right (h.label 20)).right (h.label 27)).right r1)).add
    ((((w0).right (h.label 18)).right (h.label 29)).right r5)).add
    ((((w0).right (h.label 17)).right (h.label 30)).right r5)).add
    ((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r6)).add
    ((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r9)).add
    ((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r10)).sub
    ((((((w0).right (h.label 22)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le)).sub
    (((((w0).right (h.label 22)).right (h.label 29)).right (h.label 28)).right r0)).sub
    (((((w0).right (h.label 21)).right (h.label 30)).right (h.label 28)).right r0)).sub
    (((((w0).right (h.label 20)).right (h.label 30)).right (h.label 29)).right r3)).sub
    (((((((w0).right (h.label 19)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r4)).sub
    ((w0).right (h.label 15))).sub
    (((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r7)).sub
    (((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r8)

#print axioms pieceC310
#print axioms Bounds.pieceC310

def pieceC311 (x : Raw K) :=
  x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*x.z*x.z*(41741/36864)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.y 28*x.z*x.z*(36575/18432)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 28*x.y 23*x.z*x.z*(155/192)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 27*x.y 24*x.z*x.z*(81/64)
    +x.z*1*1*1*x.y 30*x.y 30*x.y 26*x.y 25*x.z*x.z*(41/32)
    +x.z*1*1*1*x.y 30*x.y 29*x.y 28*x.y 24*(203/96)
    +x.z*1*1*1*x.y 30*x.y 29*x.y 26*x.y 26*x.z*x.z*(419/288)
    +x.z*1*1*1*x.y 30*x.y 28*x.y 28*x.y 25*(7/12)
    +x.z*1*1*1*x.y 30*x.y 28*x.y 27*x.y 26*x.z*x.z*(37/18)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 23*x.z*x.z*x.z*x.z*(3085/12288)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 24*x.z*x.z*(345/256)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 28*x.y 25*x.z*x.z*(383/384)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 30*x.y 27*x.y 26*x.z*x.z*x.z*x.z*(6329/4608)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 29*x.y 28*x.y 26*x.z*x.z*(8395/2304)
    -x.z*1*1*1*x.y 30*x.y 30*x.y 28*x.y 28*x.y 27*x.z*x.z*(695/576)
    -x.z*1*1*1*x.y 30*x.y 29*x.y 28*x.y 28*x.y 28*(49/96)
    -x.z*1*1*1*x.y 30*x.y 26*x.y 23*x.z*x.z*(29/24)

theorem Bounds.pieceC311 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC311 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,_,_,_,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s0).extend s0).extend s0
  have r0 : v (41741/36864:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 41741 36864 (by decide) (by decide)
  have r1 : v (3085/12288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3085 12288 (by decide) (by decide)
  have r2 : v (36575/18432:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 36575 18432 (by decide) (by decide)
  have r3 : v (345/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 345 256 (by decide) (by decide)
  have r4 : v (383/384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 383 384 (by decide) (by decide)
  have r5 : v (6329/4608:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 6329 4608 (by decide) (by decide)
  have r6 : v (8395/2304:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 8395 2304 (by decide) (by decide)
  have r7 : v (695/576:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 695 576 (by decide) (by decide)
  have r8 : v (155/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 155 192 (by decide) (by decide)
  have r9 : v (81/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 81 64 (by decide) (by decide)
  have r10 : v (41/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 41 32 (by decide) (by decide)
  have r11 : v (49/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 96 (by decide) (by decide)
  have r12 : v (203/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 203 96 (by decide) (by decide)
  have r13 : v (419/288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 419 288 (by decide) (by decide)
  have r14 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r15 : v (37/18:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 37 18 (by decide) (by decide)
  have r16 : v (29/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 29 24 (by decide) (by decide)
  exact (((((((((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r0).add
    ((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right h.z.le).right h.z.le).right r2)).add
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 23)).right h.z.le).right h.z.le).right r8)).add
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.label 24)).right h.z.le).right h.z.le).right r9)).add
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 26)).right (h.label 25)).right h.z.le).right h.z.le).right r10)).add
    ((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 24)).right r12)).add
    ((((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 26)).right (h.label 26)).right h.z.le).right h.z.le).right r13)).add
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 28)).right (h.label 25)).right r14)).add
    ((((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 27)).right (h.label 26)).right h.z.le).right h.z.le).right r15)).sub
    (((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 23)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r1)).sub
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 24)).right h.z.le).right h.z.le).right r3)).sub
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 25)).right h.z.le).right h.z.le).right r4)).sub
    (((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r5)).sub
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 26)).right h.z.le).right h.z.le).right r6)).sub
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 28)).right (h.label 27)).right h.z.le).right h.z.le).right r7)).sub
    (((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right (h.label 28)).right r11)).sub
    (((((((w0).right (h.label 30)).right (h.label 26)).right (h.label 23)).right h.z.le).right h.z.le).right r16)

#print axioms pieceC311
#print axioms Bounds.pieceC311


end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
