import SecondPoleLinkPeakExtraLeadC32

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 5700000
set_option maxRecDepth 23000
open Final
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}
def pieceC312 (x : Raw K) :=
  x.z*1*1*1*x.y 29*x.y 28*x.y 28*x.y 26*(7/12)
    +x.z*1*1*1*x.y 24*x.y 23
    +x.z*x.a*1*1*x.y 22*x.y 30*x.y 29*x.z*(29/24)
    +x.z*x.a*1*1*x.y 21*x.y 30*x.y 30*x.z*(23/16)
    +x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*x.z*(2839879/3145728)
    +x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*x.z*(6407/6144)
    +x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*x.z*(10313/3072)
    +x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*x.z*(1095/256)
    -x.z*1*1*1*x.y 30*x.y 25*x.y 24*(5/4)
    -x.z*1*1*1*x.y 29*x.y 26*x.y 24*(5/4)
    -x.z*1*1*1*x.y 28*x.y 27*x.y 24*(2/3)
    -x.z*1*1*1*x.y 28*x.y 26*x.y 25*(2/3)
    -x.z*1*1*1*x.y 27*x.y 26*x.y 26*x.z*x.z*(5/9)
    -x.z*x.a*1*1*x.y 22*x.y 27*x.z*(2/3)
    -x.z*x.a*1*1*x.y 19*x.y 30*x.z*(7/8)
    -x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*x.z*(94937/98304)
    -x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*x.z*(160867/32768)

theorem Bounds.pieceC312 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC312 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,_,_,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s0).extend s0).extend s0
  have w1 := (((m0).extend h.posM s1).extend s0).extend s0
  have r0 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r1 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r2 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r3 : v (5/9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 9 (by decide) (by decide)
  have r4 : v (29/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 29 24 (by decide) (by decide)
  have r5 : v (23/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 16 (by decide) (by decide)
  have r6 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have r7 : v (2839879/3145728:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2839879 3145728 (by decide) (by decide)
  have r8 : v (94937/98304:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 94937 98304 (by decide) (by decide)
  have r9 : v (160867/32768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 160867 32768 (by decide) (by decide)
  have r10 : v (6407/6144:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 6407 6144 (by decide) (by decide)
  have r11 : v (10313/3072:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10313 3072 (by decide) (by decide)
  have r12 : v (1095/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1095 256 (by decide) (by decide)
  exact (((((((((((((((((((((w0).right (h.label 29)).right (h.label 28)).right (h.label 28)).right (h.label 26)).right r1).add
    (((w0).right (h.label 24)).right (h.label 23))).add
    ((((((w1).right (h.label 22)).right (h.label 30)).right (h.label 29)).right h.z.le).right r4)).add
    ((((((w1).right (h.label 21)).right (h.label 30)).right (h.label 30)).right h.z.le).right r5)).add
    ((((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r7)).add
    ((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right h.z.le).right h.z.le).right r10)).add
    ((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right r11)).add
    ((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r12)).sub
    (((((w0).right (h.label 30)).right (h.label 25)).right (h.label 24)).right r0)).sub
    (((((w0).right (h.label 29)).right (h.label 26)).right (h.label 24)).right r0)).sub
    (((((w0).right (h.label 28)).right (h.label 27)).right (h.label 24)).right r2)).sub
    (((((w0).right (h.label 28)).right (h.label 26)).right (h.label 25)).right r2)).sub
    (((((((w0).right (h.label 27)).right (h.label 26)).right (h.label 26)).right h.z.le).right h.z.le).right r3)).sub
    (((((w1).right (h.label 22)).right (h.label 27)).right h.z.le).right r2)).sub
    (((((w1).right (h.label 19)).right (h.label 30)).right h.z.le).right r6)).sub
    (((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r8)).sub
    (((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right r9)

#print axioms pieceC312
#print axioms Bounds.pieceC312

def pieceC313 (x : Raw K) :=
  x.z*x.a*1*1*x.y 30*x.y 30*x.y 29*x.y 28*x.y 28*x.z*(3409/512)
    +x.z*x.a*1*1*x.y 30*x.y 28*x.y 23*x.z*(19/6)
    +x.z*x.a*1*1*x.y 30*x.y 27*x.y 24*x.z*(2)
    +x.z*x.a*1*1*x.y 30*x.y 26*x.y 25*x.z*(17/12)
    +x.z*x.a*1*1*x.y 29*x.y 26*x.y 26*x.z*(7/24)
    +x.z*x.a*1*1*x.y 28*x.y 27*x.y 26*x.z*(8/3)
    +x.z*x.a*x.d*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*(13223/6144)
    +x.z*x.a*x.d*1*x.y 30*x.y 30*x.y 25*x.z*(45/16)
    -x.z*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 23*x.z*x.z*x.z*(1883/1536)
    -x.z*x.a*1*1*x.y 30*x.y 30*x.y 29*x.y 24*x.z*(4501/1536)
    -x.z*x.a*1*1*x.y 30*x.y 30*x.y 28*x.y 25*x.z*(225/64)
    -x.z*x.a*1*1*x.y 30*x.y 30*x.y 27*x.y 26*x.z*x.z*x.z*(487/192)
    -x.z*x.a*1*1*x.y 30*x.y 29*x.y 28*x.y 26*x.z*(605/96)
    -x.z*x.a*1*1*x.y 30*x.y 28*x.y 28*x.y 27*x.z*(23/6)
    -x.z*x.a*1*1*x.y 26*x.y 23*x.z*(1/3)
    -x.z*x.a*x.d*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*(55/24)
    -x.z*x.a*x.d*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*(3395/768)

theorem Bounds.pieceC313 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC313 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,_,s3,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s1).extend s0).extend s0
  have w1 := (((m0).extend h.posM s1).extend s3).extend s0
  have r0 : v (1883/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1883 1536 (by decide) (by decide)
  have r1 : v (3409/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3409 512 (by decide) (by decide)
  have r2 : v (4501/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4501 1536 (by decide) (by decide)
  have r3 : v (225/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 225 64 (by decide) (by decide)
  have r4 : v (487/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 487 192 (by decide) (by decide)
  have r5 : v (605/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 605 96 (by decide) (by decide)
  have r6 : v (23/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 6 (by decide) (by decide)
  have r7 : v (19/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 6 (by decide) (by decide)
  have r8 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r9 : v (17/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 17 12 (by decide) (by decide)
  have r10 : v (7/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  have r11 : v (8/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 8 3 (by decide) (by decide)
  have r12 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r13 : v (13223/6144:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13223 6144 (by decide) (by decide)
  have r14 : v (55/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 55 24 (by decide) (by decide)
  have r15 : v (3395/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3395 768 (by decide) (by decide)
  have r16 : v (45/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 45 16 (by decide) (by decide)
  exact (((((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right h.z.le).right r1).add
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 23)).right h.z.le).right r7)).add
    ((((((w0).right (h.label 30)).right (h.label 27)).right (h.label 24)).right h.z.le).right r8)).add
    ((((((w0).right (h.label 30)).right (h.label 26)).right (h.label 25)).right h.z.le).right r9)).add
    ((((((w0).right (h.label 29)).right (h.label 26)).right (h.label 26)).right h.z.le).right r10)).add
    ((((((w0).right (h.label 28)).right (h.label 27)).right (h.label 26)).right h.z.le).right r11)).add
    ((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right r13)).add
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right r16)).sub
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 23)).right h.z.le).right h.z.le).right h.z.le).right r0)).sub
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 24)).right h.z.le).right r2)).sub
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 25)).right h.z.le).right r3)).sub
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right r4)).sub
    (((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 26)).right h.z.le).right r5)).sub
    (((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 28)).right (h.label 27)).right h.z.le).right r6)).sub
    (((((w0).right (h.label 26)).right (h.label 23)).right h.z.le).right r12)).sub
    (((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r14)).sub
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right r15)

#print axioms pieceC313
#print axioms Bounds.pieceC313

def pieceC314 (x : Raw K) :=
  x.z*x.a*x.d*1*x.y 30*x.y 29*x.y 26*x.z*(215/24)
    +x.z*x.a*x.d*1*x.y 30*x.y 28*x.y 27*x.z*(25/12)
    +x.z*x.a*x.d*x.d*x.y 30*x.y 27*x.z*(77/8)
    +x.z*(x.a^2)*1*1*x.y 22*x.y 29*(1/4)
    +x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*(7315/196608)
    +x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*(25/128)
    +x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*(11/8)
    +x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 23*x.z*x.z*(25/64)
    +x.z*(x.a^2)*1*1*x.y 30*x.y 29*x.y 28*x.y 28*(133/48)
    -x.z*x.a*x.d*1*x.y 30*x.y 23*x.z*(23/4)
    -x.z*x.a*x.d*1*x.y 27*x.y 26*x.z*(14/3)
    -x.z*x.a*x.d*x.d*x.y 30*x.y 30*x.y 29*x.z*(1141/128)
    -x.z*(x.a^2)*1*1*x.y 21*x.y 30*(5/4)
    -x.z*(x.a^2)*1*1*x.y 19
    -x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*(515/12288)
    -x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*(1547/1024)
    -x.z*(x.a^2)*1*1*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*(37/48)

theorem Bounds.pieceC314 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC314 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s1).extend s3).extend s0
  have w1 := (((m0).extend h.posM s1).extend s3).extend s3
  have w2 := (((m0).extend h.posM s2).extend s0).extend s0
  have r0 : v (215/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 215 24 (by decide) (by decide)
  have r1 : v (25/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 12 (by decide) (by decide)
  have r2 : v (23/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 4 (by decide) (by decide)
  have r3 : v (14/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 14 3 (by decide) (by decide)
  have r4 : v (1141/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1141 128 (by decide) (by decide)
  have r5 : v (77/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 77 8 (by decide) (by decide)
  have r6 : v (1/4:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 4 (by decide) (by decide)
  have r7 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r8 : v (7315/196608:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7315 196608 (by decide) (by decide)
  have r9 : v (515/12288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 515 12288 (by decide) (by decide)
  have r10 : v (1547/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1547 1024 (by decide) (by decide)
  have r11 : v (25/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 128 (by decide) (by decide)
  have r12 : v (37/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 37 48 (by decide) (by decide)
  have r13 : v (11/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 8 (by decide) (by decide)
  have r14 : v (25/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 64 (by decide) (by decide)
  have r15 : v (133/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 133 48 (by decide) (by decide)
  exact (((((((((((((((((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right r0).add
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right r1)).add
    (((((w1).right (h.label 30)).right (h.label 27)).right h.z.le).right r5)).add
    ((((w2).right (h.label 22)).right (h.label 29)).right r6)).add
    ((((((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r8)).add
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right h.z.le).right r11)).add
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right h.z.le).right r13)).add
    (((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 23)).right h.z.le).right h.z.le).right r14)).add
    ((((((w2).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right r15)).sub
    (((((w0).right (h.label 30)).right (h.label 23)).right h.z.le).right r2)).sub
    (((((w0).right (h.label 27)).right (h.label 26)).right h.z.le).right r3)).sub
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r4)).sub
    ((((w2).right (h.label 21)).right (h.label 30)).right r7)).sub
    ((w2).right (h.label 19))).sub
    (((((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r9)).sub
    (((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right h.z.le).right r10)).sub
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right h.z.le).right r12)

#print axioms pieceC314
#print axioms Bounds.pieceC314

def pieceC315 (x : Raw K) :=
  x.z*(x.a^2)*1*1*x.y 30*x.y 27*x.y 26*x.z*x.z*(7/24)
    +x.z*(x.a^2)*1*1*x.y 28*x.y 28*x.y 27*(1/3)
    +x.z*(x.a^2)*1*1*x.y 28*x.y 23*(3)
    +x.z*(x.a^2)*1*1*x.y 27*x.y 24*(5/3)
    +x.z*(x.a^2)*x.a*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*(3649/2304)
    +x.z*(x.a^2)*x.a*1*x.y 30*x.y 28*x.y 27*x.z*(97/36)
    +x.z*(x.a^2)*x.a*1*x.y 30*x.y 23*x.z*(95/24)
    +x.z*(x.a^2)*x.a*1*x.y 27*x.y 26*x.z*(25/9)
    +x.z*(x.a^2)*x.a*x.d*x.y 30*x.y 30*x.y 29*x.z*(3091/96)
    -x.z*(x.a^2)*1*1*x.y 30*x.y 29*x.y 24*(23/96)
    -x.z*(x.a^2)*1*1*x.y 30*x.y 28*x.y 25*(13/4)
    -x.z*(x.a^2)*1*1*x.y 29*x.y 28*x.y 26*(5/2)
    -x.z*(x.a^2)*x.a*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*(190853/147456)
    -x.z*(x.a^2)*x.a*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*(4145/2304)
    -x.z*(x.a^2)*x.a*1*x.y 30*x.y 30*x.y 25*x.z*(55/16)
    -x.z*(x.a^2)*x.a*1*x.y 30*x.y 29*x.y 26*x.z*(1079/144)
    -x.z*(x.a^2)*x.a*x.d*x.y 30*x.y 27*x.z*(71/3)

theorem Bounds.pieceC315 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC315 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s2).extend s0).extend s0
  have w1 := (((m0).extend h.posM s2).extend s1).extend s0
  have w2 := (((m0).extend h.posM s2).extend s1).extend s3
  have r0 : v (23/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 96 (by decide) (by decide)
  have r1 : v (13/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13 4 (by decide) (by decide)
  have r2 : v (7/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  have r3 : v (5/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 2 (by decide) (by decide)
  have r4 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r5 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have r6 : v (5/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  have r7 : v (190853/147456:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 190853 147456 (by decide) (by decide)
  have r8 : v (3649/2304:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3649 2304 (by decide) (by decide)
  have r9 : v (4145/2304:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4145 2304 (by decide) (by decide)
  have r10 : v (55/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 55 16 (by decide) (by decide)
  have r11 : v (1079/144:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1079 144 (by decide) (by decide)
  have r12 : v (97/36:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 97 36 (by decide) (by decide)
  have r13 : v (95/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 95 24 (by decide) (by decide)
  have r14 : v (25/9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 9 (by decide) (by decide)
  have r15 : v (3091/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3091 96 (by decide) (by decide)
  have r16 : v (71/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 71 3 (by decide) (by decide)
  exact ((((((((((((((((((((((w0).right (h.label 30)).right (h.label 27)).right (h.label 26)).right h.z.le).right h.z.le).right r2).add
    (((((w0).right (h.label 28)).right (h.label 28)).right (h.label 27)).right r4)).add
    ((((w0).right (h.label 28)).right (h.label 23)).right r5)).add
    ((((w0).right (h.label 27)).right (h.label 24)).right r6)).add
    (((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r8)).add
    ((((((w1).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right r12)).add
    (((((w1).right (h.label 30)).right (h.label 23)).right h.z.le).right r13)).add
    (((((w1).right (h.label 27)).right (h.label 26)).right h.z.le).right r14)).add
    ((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r15)).sub
    (((((w0).right (h.label 30)).right (h.label 29)).right (h.label 24)).right r0)).sub
    (((((w0).right (h.label 30)).right (h.label 28)).right (h.label 25)).right r1)).sub
    (((((w0).right (h.label 29)).right (h.label 28)).right (h.label 26)).right r3)).sub
    ((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right r7)).sub
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right r9)).sub
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right r10)).sub
    ((((((w1).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right r11)).sub
    (((((w2).right (h.label 30)).right (h.label 27)).right h.z.le).right r16)

#print axioms pieceC315
#print axioms Bounds.pieceC315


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
def pieceC316 (x : Raw K) :=
  x.z*(x.a^2)*(x.a^2)*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(359/96)
    +x.z*(x.a^2)*(x.a^2)*1*x.y 30*x.y 29*x.y 28*(125/12)
    +x.z*(x.a^2)*(x.a^2)*1*x.y 29*x.y 26*(5/4)
    +x.z*(x.a^2)*(x.a^2)*1*x.y 28*x.y 27*(3)
    +x.z*(x.a^2)*(x.a^2)*x.a*x.y 30*x.y 27*x.z*(19/24)
    +x.z*(x.a^2)*(x.a^2)*(x.a^2)*x.y 30*x.y 29*(2521/144)
    +x.z*(x.a^2)*x.d*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(2919/512)
    +x.z*(x.a^2)*x.d*1*x.y 30*x.y 25*(93/8)
    -x.z*(x.a^2)*(x.a^2)*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(10675/1536)
    -x.z*(x.a^2)*(x.a^2)*1*x.y 30*x.y 25*(25/12)
    -x.z*(x.a^2)*(x.a^2)*1*x.y 23*(2/3)
    -x.z*(x.a^2)*(x.a^2)*x.a*x.y 30*x.y 30*x.y 29*x.z*(535/768)
    -x.z*(x.a^2)*(x.a^2)*(x.a^2)*x.y 27*(29/9)
    -x.z*(x.a^2)*(x.a^2)*x.d*x.y 30*x.y 29*(1165/48)
    -x.z*(x.a^2)*(x.a^2)*x.d*x.y 27*(25/3)
    -x.z*(x.a^2)*x.d*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(175/32)
    -x.z*(x.a^2)*x.d*1*x.y 30*x.y 29*x.y 28*(7/8)

theorem Bounds.pieceC316 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC316 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s2).extend s2).extend s0
  have w1 := (((m0).extend h.posM s2).extend s2).extend s1
  have w2 := (((m0).extend h.posM s2).extend s2).extend s2
  have w3 := (((m0).extend h.posM s2).extend s2).extend s3
  have w4 := (((m0).extend h.posM s2).extend s3).extend s0
  have r0 : v (10675/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10675 1536 (by decide) (by decide)
  have r1 : v (359/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 359 96 (by decide) (by decide)
  have r2 : v (125/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 125 12 (by decide) (by decide)
  have r3 : v (25/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 12 (by decide) (by decide)
  have r4 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r5 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have r6 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r7 : v (535/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 535 768 (by decide) (by decide)
  have r8 : v (19/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 24 (by decide) (by decide)
  have r9 : v (2521/144:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2521 144 (by decide) (by decide)
  have r10 : v (29/9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 29 9 (by decide) (by decide)
  have r11 : v (1165/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1165 48 (by decide) (by decide)
  have r12 : v (25/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 3 (by decide) (by decide)
  have r13 : v (2919/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2919 512 (by decide) (by decide)
  have r14 : v (175/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 175 32 (by decide) (by decide)
  have r15 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have r16 : v (93/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 93 8 (by decide) (by decide)
  exact ((((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r1).add
    (((((w0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r2)).add
    ((((w0).right (h.label 29)).right (h.label 26)).right r4)).add
    ((((w0).right (h.label 28)).right (h.label 27)).right r5)).add
    (((((w1).right (h.label 30)).right (h.label 27)).right h.z.le).right r8)).add
    ((((w2).right (h.label 30)).right (h.label 29)).right r9)).add
    ((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r13)).add
    ((((w4).right (h.label 30)).right (h.label 25)).right r16)).sub
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r0)).sub
    ((((w0).right (h.label 30)).right (h.label 25)).right r3)).sub
    (((w0).right (h.label 23)).right r6)).sub
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r7)).sub
    (((w2).right (h.label 27)).right r10)).sub
    ((((w3).right (h.label 30)).right (h.label 29)).right r11)).sub
    (((w3).right (h.label 27)).right r12)).sub
    (((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r14)).sub
    (((((w4).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r15)

#print axioms pieceC316
#print axioms Bounds.pieceC316

def pieceC317 (x : Raw K) :=
  x.z*(x.a^2)*x.d*1*x.y 29*x.y 26*(53/8)
    +x.z*(x.a^2)*x.d*x.d*x.y 27*(25)
    +x.z*(x.a*x.f)*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(19/48)
    +x.z*(x.a*x.f)*1*x.y 30*x.y 29*x.y 28*(7/32)
    +x.z*(x.a*x.f)*1*x.y 28*x.y 27*(2/3)
    +x.z*(x.a*x.f)*1*x.y 23*(2/3)
    +x.z*(x.a*x.f)*x.a*x.y 30*x.y 27*x.z*(49/24)
    +x.z*(x.a*x.f)*(x.a^2)*x.y 30*x.y 29*(65/72)
    +x.z*(x.a*x.f)*(x.a^2)*x.y 27*(10/9)
    +x.z*(x.a*x.f)*x.d*x.y 30*x.y 29*(35/12)
    -x.z*(x.a^2)*x.d*1*x.y 28*x.y 27*(12)
    -x.z*(x.a^2)*x.d*1*x.y 23*(7)
    -x.z*(x.a^2)*x.d*x.d*x.y 30*x.y 29*(175/8)
    -x.z*(x.a*x.f)*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(623/1536)
    -x.z*(x.a*x.f)*1*x.y 30*x.y 25*(5/6)
    -x.z*(x.a*x.f)*1*x.y 29*x.y 26*(7/12)
    -x.z*(x.a*x.f)*x.a*x.y 30*x.y 30*x.y 29*x.z*(233/96)

theorem Bounds.pieceC317 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC317 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,s1,s2,s3,_,s5,_⟩ := h.small
  have w0 := (((m0).extend h.posM s2).extend s3).extend s0
  have w1 := (((m0).extend h.posM s2).extend s3).extend s3
  have w2 := ((m0).extend h.posM s5).extend s0
  have w3 := ((m0).extend h.posM s5).extend s1
  have w4 := ((m0).extend h.posM s5).extend s2
  have w5 := ((m0).extend h.posM s5).extend s3
  have r0 : v (53/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 53 8 (by decide) (by decide)
  have r1 : v (12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 12 (by decide)).le
  have r2 : v (7:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 7 (by decide)).le
  have r3 : v (175/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 175 8 (by decide) (by decide)
  have r4 : v (25:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 25 (by decide)).le
  have r5 : v (623/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 623 1536 (by decide) (by decide)
  have r6 : v (19/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 48 (by decide) (by decide)
  have r7 : v (7/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 32 (by decide) (by decide)
  have r8 : v (5/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 6 (by decide) (by decide)
  have r9 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r10 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r11 : v (233/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 233 96 (by decide) (by decide)
  have r12 : v (49/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 24 (by decide) (by decide)
  have r13 : v (65/72:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 65 72 (by decide) (by decide)
  have r14 : v (10/9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10 9 (by decide) (by decide)
  have r15 : v (35/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 12 (by decide) (by decide)
  exact (((((((((((((((((((w0).right (h.label 29)).right (h.label 26)).right r0).add
    (((w1).right (h.label 27)).right r4)).add
    (((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r6)).add
    (((((w2).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r7)).add
    ((((w2).right (h.label 28)).right (h.label 27)).right r10)).add
    (((w2).right (h.label 23)).right r10)).add
    (((((w3).right (h.label 30)).right (h.label 27)).right h.z.le).right r12)).add
    ((((w4).right (h.label 30)).right (h.label 29)).right r13)).add
    (((w4).right (h.label 27)).right r14)).add
    ((((w5).right (h.label 30)).right (h.label 29)).right r15)).sub
    ((((w0).right (h.label 28)).right (h.label 27)).right r1)).sub
    (((w0).right (h.label 23)).right r2)).sub
    ((((w1).right (h.label 30)).right (h.label 29)).right r3)).sub
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r5)).sub
    ((((w2).right (h.label 30)).right (h.label 25)).right r8)).sub
    ((((w2).right (h.label 29)).right (h.label 26)).right r9)).sub
    ((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r11)

#print axioms pieceC317
#print axioms Bounds.pieceC317

def pieceC318 (x : Raw K) :=
  x.z*x.d*1*1*x.y 19
    +x.z*x.d*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*(9131/12288)
    +x.z*x.d*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*(9667/3072)
    +x.z*x.d*1*1*x.y 30*x.y 30*x.y 23*x.z*x.z*(61/64)
    +x.z*x.d*1*1*x.y 30*x.y 29*x.y 24*(157/96)
    +x.z*x.d*1*1*x.y 30*x.y 28*x.y 25*(25/12)
    +x.z*x.d*1*1*x.y 30*x.y 27*x.y 26*x.z*x.z*(3/2)
    +x.z*x.d*1*1*x.y 29*x.y 28*x.y 26*(25/12)
    +x.z*x.d*1*1*x.y 28*x.y 28*x.y 27*(4/3)
    -x.z*(x.a*x.f)*x.d*x.y 27*(10/3)
    -x.z*x.d*1*1*x.y 22*x.y 29*(5/8)
    -x.z*x.d*1*1*x.y 21*x.y 30*(5/8)
    -x.z*x.d*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*(134309/196608)
    -x.z*x.d*1*1*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*(1213/1536)
    -x.z*x.d*1*1*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*(3215/1536)
    -x.z*x.d*1*1*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*(259/96)
    -x.z*x.d*1*1*x.y 30*x.y 29*x.y 28*x.y 28*(287/96)

theorem Bounds.pieceC318 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC318 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,_,_,s3,_,s5,_⟩ := h.small
  have w0 := ((m0).extend h.posM s5).extend s3
  have w1 := (((m0).extend h.posM s3).extend s0).extend s0
  have r0 : v (10/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10 3 (by decide) (by decide)
  have r1 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have r2 : v (134309/196608:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 134309 196608 (by decide) (by decide)
  have r3 : v (9131/12288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9131 12288 (by decide) (by decide)
  have r4 : v (9667/3072:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9667 3072 (by decide) (by decide)
  have r5 : v (1213/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1213 1536 (by decide) (by decide)
  have r6 : v (3215/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3215 1536 (by decide) (by decide)
  have r7 : v (259/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 259 96 (by decide) (by decide)
  have r8 : v (61/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 61 64 (by decide) (by decide)
  have r9 : v (287/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 287 96 (by decide) (by decide)
  have r10 : v (157/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 157 96 (by decide) (by decide)
  have r11 : v (25/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 12 (by decide) (by decide)
  have r12 : v (3/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have r13 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  exact (((((((((((((((((w1).right (h.label 19)).add
    (((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r3)).add
    (((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right h.z.le).right r4)).add
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 23)).right h.z.le).right h.z.le).right r8)).add
    (((((w1).right (h.label 30)).right (h.label 29)).right (h.label 24)).right r10)).add
    (((((w1).right (h.label 30)).right (h.label 28)).right (h.label 25)).right r11)).add
    (((((((w1).right (h.label 30)).right (h.label 27)).right (h.label 26)).right h.z.le).right h.z.le).right r12)).add
    (((((w1).right (h.label 29)).right (h.label 28)).right (h.label 26)).right r11)).add
    (((((w1).right (h.label 28)).right (h.label 28)).right (h.label 27)).right r13)).sub
    (((w0).right (h.label 27)).right r0)).sub
    ((((w1).right (h.label 22)).right (h.label 29)).right r1)).sub
    ((((w1).right (h.label 21)).right (h.label 30)).right r1)).sub
    ((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r2)).sub
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right h.z.le).right r5)).sub
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right h.z.le).right r6)).sub
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right h.z.le).right r7)).sub
    ((((((w1).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right r9)

#print axioms pieceC318
#print axioms Bounds.pieceC318

def pieceC319 (x : Raw K) :=
  x.z*x.d*x.d*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(27/32)
    +x.z*x.d*x.d*1*x.y 30*x.y 29*x.y 28*(21/16)
    +x.z*x.d*x.d*1*x.y 23*(2)
    +x.z*x.d*x.d*x.d*x.y 30*x.y 29*(35/24)
    +x.z*x.f*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*(655/4608)
    +x.z*x.f*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*(385/1152)
    -x.z*x.d*1*1*x.y 28*x.y 23*(2)
    -x.z*x.d*1*1*x.y 27*x.y 24*(4/3)
    -x.z*x.d*1*1*x.y 26*x.y 25*(2/3)
    -x.z*x.d*x.d*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(203/256)
    -x.z*x.d*x.d*1*x.y 30*x.y 25*(3/2)
    -x.z*x.d*x.d*1*x.y 29*x.y 26*(3/2)
    -x.z*x.d*x.d*x.d*x.y 27*(5/3)
    -x.z*x.f*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*(9863/73728)
    -x.z*x.f*1*x.y 30*x.y 30*x.y 25*x.z*(11/64)
    -x.z*x.f*1*x.y 30*x.y 29*x.y 26*x.z*(4/9)
    -x.z*x.f*1*x.y 30*x.y 28*x.y 27*x.z*(7/36)

theorem Bounds.pieceC319 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC319 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,_,_,s3,s4,_,_⟩ := h.small
  have w0 := (((m0).extend h.posM s3).extend s0).extend s0
  have w1 := (((m0).extend h.posM s3).extend s3).extend s0
  have w2 := (((m0).extend h.posM s3).extend s3).extend s3
  have w3 := ((m0).extend h.posM s4).extend s0
  have r0 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r1 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r2 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r3 : v (203/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 203 256 (by decide) (by decide)
  have r4 : v (27/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 32 (by decide) (by decide)
  have r5 : v (21/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 16 (by decide) (by decide)
  have r6 : v (3/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have r7 : v (35/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 24 (by decide) (by decide)
  have r8 : v (5/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  have r9 : v (9863/73728:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9863 73728 (by decide) (by decide)
  have r10 : v (655/4608:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 655 4608 (by decide) (by decide)
  have r11 : v (385/1152:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 385 1152 (by decide) (by decide)
  have r12 : v (11/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 64 (by decide) (by decide)
  have r13 : v (4/9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 9 (by decide) (by decide)
  have r14 : v (7/36:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 36 (by decide) (by decide)
  exact ((((((((((((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r4).add
    (((((w1).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r5)).add
    (((w1).right (h.label 23)).right r0)).add
    ((((w2).right (h.label 30)).right (h.label 29)).right r7)).add
    (((((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r10)).add
    (((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right r11)).sub
    ((((w0).right (h.label 28)).right (h.label 23)).right r0)).sub
    ((((w0).right (h.label 27)).right (h.label 24)).right r1)).sub
    ((((w0).right (h.label 26)).right (h.label 25)).right r2)).sub
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r3)).sub
    ((((w1).right (h.label 30)).right (h.label 25)).right r6)).sub
    ((((w1).right (h.label 29)).right (h.label 26)).right r6)).sub
    (((w2).right (h.label 27)).right r8)).sub
    ((((((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right r9)).sub
    ((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right r12)).sub
    ((((((w3).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right r13)).sub
    ((((((w3).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right r14)

#print axioms pieceC319
#print axioms Bounds.pieceC319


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
def pieceC320 (x : Raw K) :=
  x.z*x.f*1*x.y 30*x.y 23*x.z*(7/24)
    +x.z*x.f*1*x.y 27*x.y 26*x.z*(2/9)
    +x.z*x.f*x.d*x.y 30*x.y 30*x.y 29*x.z*(119/192)
    +x.z*(x.f^2)*x.y 27*(1/9)
    -x.z*x.f*x.d*x.y 30*x.y 27*x.z*(2/3)
    -x.z*(x.f^2)*x.y 30*x.y 29*(7/72)

theorem Bounds.pieceC320 (h : Bounds v μ A B x) :
    Decays v μ 3 (A*B) (pieceC320 x) := by
  obtain ⟨m0,_,_,_,_,_,_,_,_,_,_,_⟩ := h.paired
  obtain ⟨s0,_,_,s3,s4,_,s6⟩ := h.small
  have w0 := ((m0).extend h.posM s4).extend s0
  have w1 := ((m0).extend h.posM s4).extend s3
  have w2 := (m0).extend h.posM s6
  have r0 : v (7/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  have r1 : v (2/9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 9 (by decide) (by decide)
  have r2 : v (119/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 119 192 (by decide) (by decide)
  have r3 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r4 : v (7/72:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 72 (by decide) (by decide)
  have r5 : v (1/9:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 9 (by decide) (by decide)
  exact (((((((((w0).right (h.label 30)).right (h.label 23)).right h.z.le).right r0).add
    (((((w0).right (h.label 27)).right (h.label 26)).right h.z.le).right r1)).add
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r2)).add
    (((w2).right (h.label 27)).right r5)).sub
    (((((w1).right (h.label 30)).right (h.label 27)).right h.z.le).right r3)).sub
    ((((w2).right (h.label 30)).right (h.label 29)).right r4)

#print axioms pieceC320
#print axioms Bounds.pieceC320


section

variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_C3 (k : Source x Y T V W P L) :
    termC3 V W P-(1/8*x.y 29*x.a*x.f^2)=
      pieceC30 x+pieceC31 x+pieceC32 x+pieceC33 x+pieceC34 x+pieceC35 x+pieceC36 x+pieceC37 x+pieceC38 x+pieceC39 x+pieceC310 x+pieceC311 x+pieceC312 x+pieceC313 x+pieceC314 x+pieceC315 x+pieceC316 x+pieceC317 x+pieceC318 x+pieceC319 x+pieceC320 x := by
  unfold termC3
  rw [k.solveP12,k.solveP14,k.solveP15,k.solveP17,k.solveV2,k.solveV3,k.solveV5,k.solveW2,k.solveW3]
  unfold pieceC30 pieceC31 pieceC32 pieceC33 pieceC34 pieceC35 pieceC36 pieceC37 pieceC38 pieceC39 pieceC310 pieceC311 pieceC312 pieceC313 pieceC314 pieceC315 pieceC316 pieceC317 pieceC318 pieceC319 pieceC320
  ring

theorem Bounds.decays_C3 (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 3 (A*B) (termC3 V W P-(1/8*x.y 29*x.a*x.f^2)) := by
  rw [k.equation_C3]
  exact ((((((((((((((((((((h.pieceC30).add h.pieceC31).add h.pieceC32).add h.pieceC33).add h.pieceC34).add h.pieceC35).add h.pieceC36).add h.pieceC37).add h.pieceC38).add h.pieceC39).add h.pieceC310).add h.pieceC311).add h.pieceC312).add h.pieceC313).add h.pieceC314).add h.pieceC315).add h.pieceC316).add h.pieceC317).add h.pieceC318).add h.pieceC319).add h.pieceC320

#print axioms Source.equation_C3
#print axioms Bounds.decays_C3

end

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
