import SecondPoleLinkPeakExtraMeasure
import SecondPoleLinkPeakExtraHighSix

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockc00 (x : Raw K) :=
  x.a*1*1*1*x.y 20
    +x.a*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*x.z*x.z*(10693/12288)
    +x.a*1*1*1*x.y 30*x.y 30*x.y 24*x.z*x.z*(39/64)
    +x.a*1*1*1*x.y 30*x.y 28*x.y 26*x.z*x.z*(7/12)
    +x.a*1*1*1*x.y 28*x.y 28*x.y 28*(2)
    +x.a*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*x.z*(7475/16384)
    +x.a*x.a*1*1*x.y 30*x.y 28*x.y 28*x.z*(47/8)
    +x.a*x.a*1*1*x.y 30*x.y 24*x.z*(5/8)
    +x.a*x.a*x.d*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(615/64)
    -x.a*1*1*1*x.y 22*x.y 30*x.z*x.z
    -x.a*1*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*x.z*x.z*(45875/393216)
    -x.a*1*1*1*x.y 30*x.y 30*x.y 30*x.y 26*x.z*x.z*x.z*x.z*(23/48)
    -x.a*1*1*1*x.y 30*x.y 30*x.y 28*x.y 28*x.z*x.z*(409/192)
    -x.a*1*1*1*x.y 26*x.y 26*x.z*x.z*(1/3)
    -x.a*x.a*1*1*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*x.z*(835/256)
    -x.a*x.a*1*1*x.y 30*x.y 30*x.y 26*x.z*x.z*x.z*(5/16)
    -x.a*x.a*1*1*x.y 28*x.y 26*x.z

theorem Bounds.blockc00 (h : Bounds v μ A B x) :
    Decays v μ 3 A (blockc00 x) := by
  obtain ⟨c0,_,_⟩ := h.primary
  obtain ⟨s0,s1,_,s3,_,_,_⟩ := h.small
  have w0 := (((c0).extend h.posA s0).extend s0).extend s0
  have w1 := (((c0).extend h.posA s1).extend s0).extend s0
  have w2 := (((c0).extend h.posA s1).extend s3).extend s0
  have r0 : v (45875/393216:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 45875 393216 (by decide) (by decide)
  have r1 : v (10693/12288:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10693 12288 (by decide) (by decide)
  have r2 : v (23/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 48 (by decide) (by decide)
  have r3 : v (409/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 409 192 (by decide) (by decide)
  have r4 : v (39/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 39 64 (by decide) (by decide)
  have r5 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r6 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r7 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r8 : v (7475/16384:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7475 16384 (by decide) (by decide)
  have r9 : v (835/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 835 256 (by decide) (by decide)
  have r10 : v (5/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 16 (by decide) (by decide)
  have r11 : v (47/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 47 8 (by decide) (by decide)
  have r12 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have r13 : v (615/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 615 64 (by decide) (by decide)
  exact (((((((((((((((((w0).right (h.label 20)).add
    (((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r1)).add
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 24)).right h.z.le).right h.z.le).right r4)).add
    (((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 26)).right h.z.le).right h.z.le).right r5)).add
    (((((w0).right (h.label 28)).right (h.label 28)).right (h.label 28)).right r6)).add
    ((((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r8)).add
    ((((((w1).right (h.label 30)).right (h.label 28)).right (h.label 28)).right h.z.le).right r11)).add
    (((((w1).right (h.label 30)).right (h.label 24)).right h.z.le).right r12)).add
    ((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r13)).sub
    (((((w0).right (h.label 22)).right (h.label 30)).right h.z.le).right h.z.le)).sub
    ((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r0)).sub
    ((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r2)).sub
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 28)).right h.z.le).right h.z.le).right r3)).sub
    ((((((w0).right (h.label 26)).right (h.label 26)).right h.z.le).right h.z.le).right r7)).sub
    (((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right r9)).sub
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right r10)).sub
    ((((w1).right (h.label 28)).right (h.label 26)).right h.z.le)

#print axioms blockc00
#print axioms Bounds.blockc00

def blockc01 (x : Raw K) :=
  x.a*x.a*x.d*1*x.y 26*x.z*(3)
    +x.a*x.a*x.d*x.d*x.y 30*x.z*(75/2)
    +x.a*(x.a^2)*1*1*x.y 28*x.y 28*(37/3)
    +x.a*(x.a^2)*x.a*1*x.y 30*x.y 28*x.z*(511/24)
    +x.a*(x.a^2)*x.a*1*x.y 26*x.z*(2/3)
    +x.a*(x.a^2)*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(365/32)
    +x.a*(x.a^2)*(x.a^2)*x.d*(12)
    -x.a*x.a*x.d*1*x.y 30*x.y 28*x.z*(123/4)
    -x.a*(x.a^2)*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(965/2048)
    -x.a*(x.a^2)*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(227/96)
    -x.a*(x.a^2)*1*1*x.y 30*x.y 26*x.z*x.z*(2/3)
    -x.a*(x.a^2)*1*1*x.y 24*(1/3)
    -x.a*(x.a^2)*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(3985/768)
    -x.a*(x.a^2)*x.a*x.d*x.y 30*x.z*(125/2)
    -x.a*(x.a^2)*(x.a^2)*1*x.y 28*(5)
    -x.a*(x.a^2)*(x.a^2)*x.a*x.y 30*x.z*(15/4)
    -x.a*(x.a^2)*(x.a^2)*(x.a^2)*(10/3)

theorem Bounds.blockc01 (h : Bounds v μ A B x) :
    Decays v μ 3 A (blockc01 x) := by
  obtain ⟨c0,_,_⟩ := h.primary
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (((c0).extend h.posA s1).extend s3).extend s0
  have w1 := (((c0).extend h.posA s1).extend s3).extend s3
  have w2 := (((c0).extend h.posA s2).extend s0).extend s0
  have w3 := (((c0).extend h.posA s2).extend s1).extend s0
  have w4 := (((c0).extend h.posA s2).extend s1).extend s3
  have w5 := (((c0).extend h.posA s2).extend s2).extend s0
  have w6 := (((c0).extend h.posA s2).extend s2).extend s1
  have w7 := (((c0).extend h.posA s2).extend s2).extend s2
  have w8 := (((c0).extend h.posA s2).extend s2).extend s3
  have r0 : v (123/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 123 4 (by decide) (by decide)
  have r1 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have r2 : v (75/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 75 2 (by decide) (by decide)
  have r3 : v (965/2048:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 965 2048 (by decide) (by decide)
  have r4 : v (227/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 227 96 (by decide) (by decide)
  have r5 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r6 : v (37/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 37 3 (by decide) (by decide)
  have r7 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r8 : v (3985/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3985 768 (by decide) (by decide)
  have r9 : v (511/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 511 24 (by decide) (by decide)
  have r10 : v (125/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 125 2 (by decide) (by decide)
  have r11 : v (365/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 365 32 (by decide) (by decide)
  have r12 : v (5:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 5 (by decide)).le
  have r13 : v (15/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 4 (by decide) (by decide)
  have r14 : v (10/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10 3 (by decide) (by decide)
  have r15 : v (12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 12 (by decide)).le
  exact (((((((((((((((((((w0).right (h.label 26)).right h.z.le).right r1).add
    ((((w1).right (h.label 30)).right h.z.le).right r2)).add
    ((((w2).right (h.label 28)).right (h.label 28)).right r6)).add
    (((((w3).right (h.label 30)).right (h.label 28)).right h.z.le).right r9)).add
    ((((w3).right (h.label 26)).right h.z.le).right r5)).add
    ((((((w5).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r11)).add
    ((w8).right r15)).sub
    (((((w0).right (h.label 30)).right (h.label 28)).right h.z.le).right r0)).sub
    ((((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r3)).sub
    (((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r4)).sub
    ((((((w2).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r5)).sub
    (((w2).right (h.label 24)).right r7)).sub
    ((((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r8)).sub
    ((((w4).right (h.label 30)).right h.z.le).right r10)).sub
    (((w5).right (h.label 28)).right r12)).sub
    ((((w6).right (h.label 30)).right h.z.le).right r13)).sub
    ((w7).right r14)

#print axioms blockc01
#print axioms Bounds.blockc01

def blockc02 (x : Raw K) :=
  x.a*(x.a^2)*x.d*1*x.y 30*x.y 30*x.z*x.z*(75/8)
    +x.a*(x.a^2)*x.d*x.d*(100)
    +x.a*(x.a*x.f)*1*x.y 28*(2)
    +x.a*(x.a*x.f)*x.a*x.y 30*x.z*(2)
    +x.a*x.d*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(271/32)
    +x.a*x.d*1*1*x.y 30*x.y 26*x.z*x.z*(9/4)
    +x.a*x.d*x.d*1*x.y 28*(45)
    -x.a*(x.a^2)*x.d*1*x.y 28*(70)
    -x.a*(x.a*x.f)*1*x.y 30*x.y 30*x.z*x.z*(5/8)
    -x.a*(x.a*x.f)*(x.a^2)*(4/3)
    -x.a*(x.a*x.f)*x.d*(6)
    -x.a*x.d*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(1145/1024)
    -x.a*x.d*1*1*x.y 28*x.y 28*(16)
    -x.a*x.d*1*1*x.y 24*(2)
    -x.a*x.d*x.d*1*x.y 30*x.y 30*x.z*x.z*(225/16)
    -x.a*x.d*x.d*x.d*(40)
    -x.a*x.f*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(25/96)

theorem Bounds.blockc02 (h : Bounds v μ A B x) :
    Decays v μ 3 A (blockc02 x) := by
  obtain ⟨c0,_,_⟩ := h.primary
  obtain ⟨s0,s1,s2,s3,s4,s5,_⟩ := h.small
  have w0 := (((c0).extend h.posA s2).extend s3).extend s0
  have w1 := (((c0).extend h.posA s2).extend s3).extend s3
  have w2 := ((c0).extend h.posA s5).extend s0
  have w3 := ((c0).extend h.posA s5).extend s1
  have w4 := ((c0).extend h.posA s5).extend s2
  have w5 := ((c0).extend h.posA s5).extend s3
  have w6 := (((c0).extend h.posA s3).extend s0).extend s0
  have w7 := (((c0).extend h.posA s3).extend s3).extend s0
  have w8 := (((c0).extend h.posA s3).extend s3).extend s3
  have w9 := ((c0).extend h.posA s4).extend s0
  have r0 : v (75/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 75 8 (by decide) (by decide)
  have r1 : v (70:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 70 (by decide)).le
  have r2 : v (100:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 100 (by decide)).le
  have r3 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have r4 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r5 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r6 : v (6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have r7 : v (1145/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1145 1024 (by decide) (by decide)
  have r8 : v (271/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 271 32 (by decide) (by decide)
  have r9 : v (9/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 4 (by decide) (by decide)
  have r10 : v (16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 16 (by decide)).le
  have r11 : v (225/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have r12 : v (45:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 45 (by decide)).le
  have r13 : v (40:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 40 (by decide)).le
  have r14 : v (25/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 96 (by decide) (by decide)
  exact (((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r0).add
    ((w1).right r2)).add
    (((w2).right (h.label 28)).right r4)).add
    ((((w3).right (h.label 30)).right h.z.le).right r4)).add
    (((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r8)).add
    ((((((w6).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r9)).add
    (((w7).right (h.label 28)).right r12)).sub
    (((w0).right (h.label 28)).right r1)).sub
    ((((((w2).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r3)).sub
    ((w4).right r5)).sub
    ((w5).right r6)).sub
    ((((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r7)).sub
    ((((w6).right (h.label 28)).right (h.label 28)).right r10)).sub
    (((w6).right (h.label 24)).right r4)).sub
    ((((((w7).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r11)).sub
    ((w8).right r13)).sub
    ((((((((w9).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r14)

#print axioms blockc02
#print axioms Bounds.blockc02

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Raw K}

def blockc03 (x : Raw K) :=
  x.a*x.f*1*x.y 30*x.y 28*x.z*(5/6)
    +x.f*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(125/1024)
    +x.f*1*1*x.y 30*x.y 26*x.z*x.z*(5/12)
    +x.f*1*1*x.y 28*x.y 28*(2/3)
    +x.f*x.d*1*x.y 30*x.y 30*x.z*x.z*(21/32)
    +x.f*x.d*x.d*(2)
    +x.z*1*1*x.y 22*x.y 30*x.y 30*x.z*x.z*(5/8)
    +x.z*1*1*x.y 18
    -x.a*x.f*1*x.y 26*x.z*(2/3)
    -x.a*x.f*x.d*x.y 30*x.z*(1/2)
    -x.a*(x.f^2)*(1/3)
    -x.f*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(61/96)
    -x.f*1*1*x.y 24*(2/3)
    -x.f*x.d*1*x.y 28*(2)
    -x.f*x.f*x.y 30*x.z*(1/8)
    -x.z*1*1*x.y 22*x.y 28
    -x.z*1*1*x.y 20*x.y 30*(5/8)

theorem Bounds.blockc03 (h : Bounds v μ A B x) :
    Decays v μ 3 A (blockc03 x) := by
  obtain ⟨c0,c1,c2⟩ := h.primary
  obtain ⟨s0,_,_,s3,s4,_,s6⟩ := h.small
  have w0 := ((c0).extend h.posA s4).extend s0
  have w1 := ((c0).extend h.posA s4).extend s3
  have w2 := (c0).extend h.posA s6
  have w3 := ((c1).extend h.posA s0).extend s0
  have w4 := ((c1).extend h.posA s3).extend s0
  have w5 := ((c1).extend h.posA s3).extend s3
  have w6 := (c1).extend h.posA s4
  have w7 := ((c2).extend s0).extend s0
  have r0 : v (5/6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 6 (by decide) (by decide)
  have r1 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r2 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r3 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r4 : v (125/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 125 1024 (by decide) (by decide)
  have r5 : v (61/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 61 96 (by decide) (by decide)
  have r6 : v (5/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 12 (by decide) (by decide)
  have r7 : v (21/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have r8 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r9 : v (1/8:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 8 (by decide) (by decide)
  have r10 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  exact ((((((((((((((((((((w0).right (h.label 30)).right (h.label 28)).right h.z.le).right r0).add
    ((((((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r4)).add
    ((((((w3).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r6)).add
    ((((w3).right (h.label 28)).right (h.label 28)).right r1)).add
    ((((((w4).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r7)).add
    ((w5).right r8)).add
    (((((((w7).right (h.label 22)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r10)).add
    ((w7).right (h.label 18))).sub
    ((((w0).right (h.label 26)).right h.z.le).right r1)).sub
    ((((w1).right (h.label 30)).right h.z.le).right r2)).sub
    ((w2).right r3)).sub
    (((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r5)).sub
    (((w3).right (h.label 24)).right r1)).sub
    (((w4).right (h.label 28)).right r8)).sub
    ((((w6).right (h.label 30)).right h.z.le).right r9)).sub
    (((w7).right (h.label 22)).right (h.label 28))).sub
    ((((w7).right (h.label 20)).right (h.label 30)).right r10)

#print axioms blockc03
#print axioms Bounds.blockc03

def blockc04 (x : Raw K) :=
  x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*x.z*x.z*(64375/1048576)
    +x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 26*x.z*x.z*x.z*x.z*(2965/6144)
    +x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 28*x.y 28*x.z*x.z*(525/512)
    +x.z*1*1*x.y 30*x.y 28*x.y 24*(4/3)
    +x.z*1*1*x.y 30*x.y 26*x.y 26*x.z*x.z*(13/24)
    +x.z*1*1*x.y 28*x.y 28*x.y 26*(2/3)
    +x.z*x.d*1*x.y 22
    +x.z*x.d*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(399/8192)
    +x.z*x.d*1*x.y 30*x.y 30*x.y 26*x.z*x.z*(27/64)
    -x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*x.z*x.z*(45661/98304)
    -x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 24*x.z*x.z*(835/1536)
    -x.z*1*1*x.y 30*x.y 30*x.y 28*x.y 26*x.z*x.z*(105/64)
    -x.z*1*1*x.y 30*x.y 28*x.y 28*x.y 28*(7/12)
    -x.z*1*1*x.y 26*x.y 24*(2/3)
    -x.z*x.d*1*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*(49/256)
    -x.z*x.d*1*x.y 30*x.y 24*(3/4)
    -x.z*x.d*x.d*x.y 30*x.y 30*x.y 30*x.z*x.z*(35/128)

theorem Bounds.blockc04 (h : Bounds v μ A B x) :
    Decays v μ 3 A (blockc04 x) := by
  obtain ⟨_,_,c2⟩ := h.primary
  obtain ⟨s0,_,_,s3,_,_,_⟩ := h.small
  have w0 := ((c2).extend s0).extend s0
  have w1 := ((c2).extend s3).extend s0
  have w2 := ((c2).extend s3).extend s3
  have r0 : v (64375/1048576:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 64375 1048576 (by decide) (by decide)
  have r1 : v (45661/98304:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 45661 98304 (by decide) (by decide)
  have r2 : v (2965/6144:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2965 6144 (by decide) (by decide)
  have r3 : v (525/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 525 512 (by decide) (by decide)
  have r4 : v (835/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 835 1536 (by decide) (by decide)
  have r5 : v (105/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 105 64 (by decide) (by decide)
  have r6 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r7 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have r8 : v (13/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13 24 (by decide) (by decide)
  have r9 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r10 : v (399/8192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 399 8192 (by decide) (by decide)
  have r11 : v (49/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 256 (by decide) (by decide)
  have r12 : v (27/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 64 (by decide) (by decide)
  have r13 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have r14 : v (35/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 128 (by decide) (by decide)
  exact ((((((((((((((((((((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r0).add
    (((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r2)).add
    (((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 28)).right h.z.le).right h.z.le).right r3)).add
    (((((w0).right (h.label 30)).right (h.label 28)).right (h.label 24)).right r7)).add
    (((((((w0).right (h.label 30)).right (h.label 26)).right (h.label 26)).right h.z.le).right h.z.le).right r8)).add
    (((((w0).right (h.label 28)).right (h.label 28)).right (h.label 26)).right r9)).add
    ((w1).right (h.label 22))).add
    (((((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r10)).add
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r12)).sub
    ((((((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r1)).sub
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 24)).right h.z.le).right h.z.le).right r4)).sub
    ((((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 26)).right h.z.le).right h.z.le).right r5)).sub
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 28)).right (h.label 28)).right r6)).sub
    ((((w0).right (h.label 26)).right (h.label 24)).right r9)).sub
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r11)).sub
    ((((w1).right (h.label 30)).right (h.label 24)).right r13)).sub
    (((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r14)

#print axioms blockc04
#print axioms Bounds.blockc04

def blockc05 (x : Raw K) :=
  x.z*x.d*x.d*x.y 30*x.y 28*(7/8)
    -x.z*x.d*x.d*x.y 26

theorem Bounds.blockc05 (h : Bounds v μ A B x) :
    Decays v μ 3 A (blockc05 x) := by
  obtain ⟨_,_,c2⟩ := h.primary
  obtain ⟨_,_,_,s3,_,_,_⟩ := h.small
  have w0 := ((c2).extend s3).extend s3
  have r0 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  exact ((((w0).right (h.label 30)).right (h.label 28)).right r0).sub
    ((w0).right (h.label 26))

#print axioms blockc05
#print axioms Bounds.blockc05

variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_c0 (k : Source x Y T V W P L) :
    c0 V P=
      blockc00 x+blockc01 x+blockc02 x+blockc03 x+blockc04 x+blockc05 x := by
  unfold c0
  rw [k.solveP12,k.solveP14,k.solveV2]
  unfold blockc00 blockc01 blockc02 blockc03 blockc04 blockc05
  ring

theorem Bounds.decays_c0 (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 3 A (c0 V P) := by
  rw [k.equation_c0]
  exact (((((h.blockc00).add h.blockc01).add h.blockc02).add h.blockc03).add h.blockc04).add h.blockc05

#print axioms Source.equation_c0
#print axioms Bounds.decays_c0

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
