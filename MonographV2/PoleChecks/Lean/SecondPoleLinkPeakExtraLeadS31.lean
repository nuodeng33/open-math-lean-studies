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
def pieceM30 (x : Raw K) :=
  x.b*1*x.y 30*x.y 30*x.z*x.z*(21/16)
    +x.b*x.d*(10)
    +x.z*x.y 30*x.y 30*x.y 29*x.z*(535/1536)
    -x.b*1*x.y 28*(4)
    -x.b*x.a*x.y 30*x.z*(25/4)
    -x.b*(x.a^2)*(10)
    -x.z*x.y 30*x.y 27*x.z*(3/8)

theorem Bounds.pieceM30 (h : Bounds v μ A B x) :
    Decays v μ 1 B (pieceM30 x) := by
  obtain ⟨d0,_,_,_,_,d5,_,_,_⟩ := h.secondary
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (d0).extend h.posB s0
  have w1 := (d0).extend h.posB s1
  have w2 := (d0).extend h.posB s2
  have w3 := (d0).extend h.posB s3
  have w4 := d5
  have r0 : v (21/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 16 (by decide) (by decide)
  have r1 : v (4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 4 (by decide)).le
  have r2 : v (25/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 4 (by decide) (by decide)
  have r3 : v (10:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 10 (by decide)).le
  have r4 : v (535/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 535 1536 (by decide) (by decide)
  have r5 : v (3/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  exact (((((((((((w0).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r0).add
    ((w3).right r3)).add
    ((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r4)).sub
    (((w0).right (h.label 28)).right r1)).sub
    ((((w1).right (h.label 30)).right h.z.le).right r2)).sub
    ((w2).right r3)).sub
    (((((w4).right (h.label 30)).right (h.label 27)).right h.z.le).right r5)

#print axioms pieceM30
#print axioms Bounds.pieceM30


section

variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_M3 (k : Source x Y T V W P L) :
    termM3 V W-(- 7/24*x.y 29*x.y 28- 5/8*x.y 29*x.a^2+1/3*x.y 25- 2/3*x.g)=
      pieceM30 x := by
  unfold termM3
  rw [k.solveV2,k.solveV3,k.solveV4,k.solveV5,k.solveV7,k.solveW2,k.solveW3]
  unfold pieceM30
  ring

theorem Bounds.decays_M3 (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 1 B (termM3 V W-(- 7/24*x.y 29*x.y 28- 5/8*x.y 29*x.a^2+1/3*x.y 25- 2/3*x.g)) := by
  rw [k.equation_M3]
  exact h.pieceM30

#print axioms Source.equation_M3
#print axioms Bounds.decays_M3

end
def pieceN30 (x : Raw K) :=
  x.a*1*x.y 30*x.y 30*x.z*x.z*(21/16)
    +x.a*x.d*(10)
    +x.z*x.y 30*x.y 30*x.y 30*x.z*x.z*(137/1536)
    +x.z*x.y 26*(1/3)
    -x.a*1*x.y 28*(4)
    -x.a*x.a*x.y 30*x.z*(25/8)
    -x.a*(x.a^2)*(10/3)
    -x.z*x.y 30*x.y 28*(7/24)

theorem Bounds.pieceN30 (h : Bounds v μ A B x) :
    Decays v μ 1 A (pieceN30 x) := by
  obtain ⟨c0,_,c2⟩ := h.primary
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (c0).extend h.posA s0
  have w1 := (c0).extend h.posA s1
  have w2 := (c0).extend h.posA s2
  have w3 := (c0).extend h.posA s3
  have w4 := c2
  have r0 : v (21/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 16 (by decide) (by decide)
  have r1 : v (4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 4 (by decide)).le
  have r2 : v (25/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 25 8 (by decide) (by decide)
  have r3 : v (10/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 10 3 (by decide) (by decide)
  have r4 : v (10:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 10 (by decide)).le
  have r5 : v (137/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 137 1536 (by decide) (by decide)
  have r6 : v (7/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  have r7 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  exact ((((((((((((w0).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r0).add
    ((w3).right r4)).add
    (((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r5)).add
    (((w4).right (h.label 26)).right r7)).sub
    (((w0).right (h.label 28)).right r1)).sub
    ((((w1).right (h.label 30)).right h.z.le).right r2)).sub
    ((w2).right r3)).sub
    ((((w4).right (h.label 30)).right (h.label 28)).right r6)

#print axioms pieceN30
#print axioms Bounds.pieceN30


section

variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_N3 (k : Source x Y T V W P L) :
    termN3 V W-(- 2/3*x.f)=
      pieceN30 x := by
  unfold termN3
  rw [k.solveV2,k.solveV4,k.solveV6,k.solveW2]
  unfold pieceN30
  ring

theorem Bounds.decays_N3 (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 1 A (termN3 V W-(- 2/3*x.f)) := by
  rw [k.equation_N3]
  exact h.pieceN30

#print axioms Source.equation_N3
#print axioms Bounds.decays_N3

end
def pieceM50 (t : K) (x : Raw K) :=
  (t*(x.a*x.b))*(6)
    +(t*x.b)*x.y 30*x.z*(1/4)
    +(t*x.z)*x.y 27*(1/3)
    -(t*x.z)*x.y 30*x.y 29*(31/96)

theorem Bounds.pieceM50 (t : K) (ht : v t=A) (h : Bounds v μ A B x) :
    Decays v μ 1 B (pieceM50 t x) := by
  obtain ⟨_,u1,u2,u3,_,_,_,_⟩ := h.cross ht
  have w0 := u3
  have w1 := u2
  have w2 := u1
  have r0 : v (6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have r1 : v (1/4:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 4 (by decide) (by decide)
  have r2 : v (31/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 31 96 (by decide) (by decide)
  have r3 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  exact ((((w0).right r0).add
    ((((w1).right (h.label 30)).right h.z.le).right r1)).add
    (((w2).right (h.label 27)).right r3)).sub
    ((((w2).right (h.label 30)).right (h.label 29)).right r2)

#print axioms pieceM50
#print axioms Bounds.pieceM50


section

variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_M5 (k : Source x Y T V W P L) (t : K) :
    t*(termM5 V-(1/4*x.y 29*x.a))=
      pieceM50 t x := by
  unfold termM5
  rw [k.solveV2,k.solveV3,k.solveV5]
  unfold pieceM50
  ring

theorem Bounds.decays_M5 (t : K) (ht : v t=A) (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 1 B (t*(termM5 V-(1/4*x.y 29*x.a))) := by
  rw [k.equation_M5]
  exact h.pieceM50 t ht

#print axioms Source.equation_M5
#print axioms Bounds.decays_M5

end
def pieceG30 (t : K) (x : Raw K) :=
  (t*x.a)*1*x.y 29*x.y 28*(1/2)
    +(t*x.a)*x.a*x.y 30*x.y 29*x.z*(57/32)
    +(t*(x.a*x.b))*x.d*(60)
    +(t*x.b)*1*x.y 30*x.y 28*x.z*(1/2)
    +(t*x.b)*x.a*x.y 30*x.y 30*x.z*x.z*(223/32)
    +(t*x.e)*(3/2)
    -(t*x.a)*1*x.y 30*x.y 30*x.y 29*x.z*x.z*(87/512)
    -(t*x.a)*x.a*x.y 27*x.z*(3/2)
    -(t*x.a)*(x.a^2)*x.y 29*(5/24)
    -(t*x.a)*x.d*x.y 29*(5/4)
    -(t*(x.a*x.b))*(x.a^2)*(60)
    -(t*(x.a*x.g))
    -(t*x.b)*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(81/512)
    -(t*x.b)*x.a*x.y 28*(21)
    -(t*x.b)*(x.a^2)*x.y 30*x.z*(65/8)
    -(t*x.b)*x.d*x.y 30*x.z*(5/4)
    -(t*(x.b*x.f))

theorem Bounds.pieceG30 (t : K) (ht : v t=A) (h : Bounds v μ A B x) :
    Decays v μ 2 B (pieceG30 t x) := by
  obtain ⟨u0,_,u2,u3,_,u5,u6,u7⟩ := h.cross ht
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (u0).extend h.posB s0
  have w1 := (u0).extend h.posB s1
  have w2 := (u0).extend h.posB s2
  have w3 := (u0).extend h.posB s3
  have w4 := (u3).extend s2
  have w5 := (u3).extend s3
  have w6 := u5
  have w7 := (u2).extend s0
  have w8 := (u2).extend s1
  have w9 := (u2).extend s2
  have w10 := (u2).extend s3
  have w11 := u6
  have w12 := u7
  have r0 : v (87/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 87 512 (by decide) (by decide)
  have r1 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r2 : v (57/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 57 32 (by decide) (by decide)
  have r3 : v (3/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have r4 : v (5/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 24 (by decide) (by decide)
  have r5 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have r6 : v (60:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 60 (by decide)).le
  have r7 : v (81/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 81 512 (by decide) (by decide)
  have r8 : v (223/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 223 32 (by decide) (by decide)
  have r9 : v (21:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 21 (by decide)).le
  have r10 : v (65/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 65 8 (by decide) (by decide)
  exact (((((((((((((((((((w0).right (h.label 29)).right (h.label 28)).right r1).add
    (((((w1).right (h.label 30)).right (h.label 29)).right h.z.le).right r2)).add
    ((w5).right r6)).add
    (((((w7).right (h.label 30)).right (h.label 28)).right h.z.le).right r1)).add
    ((((((w8).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r8)).add
    ((w12).right r3)).sub
    (((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r0)).sub
    ((((w1).right (h.label 27)).right h.z.le).right r3)).sub
    (((w2).right (h.label 29)).right r4)).sub
    (((w3).right (h.label 29)).right r5)).sub
    ((w4).right r6)).sub
    (w6)).sub
    ((((((((w7).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r7)).sub
    (((w8).right (h.label 28)).right r9)).sub
    ((((w9).right (h.label 30)).right h.z.le).right r10)).sub
    ((((w10).right (h.label 30)).right h.z.le).right r5)).sub
    (w11)

#print axioms pieceG30
#print axioms Bounds.pieceG30

def pieceG31 (t : K) (x : Raw K) :=
  (t*x.g)*x.y 30*x.z*(1/12)
    +(t*x.z)*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(147/1024)
    +(t*x.z)*1*x.y 30*x.y 25*(1/3)
    +(t*x.z)*1*x.y 29*x.y 26*(1/3)
    +(t*x.z)*x.d*x.y 27
    -(t*x.z)*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(21/128)
    -(t*x.z)*1*x.y 30*x.y 29*x.y 28*(49/192)
    -(t*x.z)*1*x.y 23*(1/2)
    -(t*x.z)*x.d*x.y 30*x.y 29*(7/8)

theorem Bounds.pieceG31 (t : K) (ht : v t=A) (h : Bounds v μ A B x) :
    Decays v μ 2 B (pieceG31 t x) := by
  obtain ⟨_,u1,_,_,u4,_,_,_⟩ := h.cross ht
  obtain ⟨s0,_,_,s3,_,_,_⟩ := h.small
  have w0 := u4
  have w1 := (u1).extend s0
  have w2 := (u1).extend s3
  have r0 : v (1/12:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 12 (by decide) (by decide)
  have r1 : v (147/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 147 1024 (by decide) (by decide)
  have r2 : v (21/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 128 (by decide) (by decide)
  have r3 : v (49/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 192 (by decide) (by decide)
  have r4 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r5 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r6 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  exact (((((((((((w0).right (h.label 30)).right h.z.le).right r0).add
    ((((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r1)).add
    ((((w1).right (h.label 30)).right (h.label 25)).right r4)).add
    ((((w1).right (h.label 29)).right (h.label 26)).right r4)).add
    ((w2).right (h.label 27))).sub
    (((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r2)).sub
    (((((w1).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r3)).sub
    (((w1).right (h.label 23)).right r5)).sub
    ((((w2).right (h.label 30)).right (h.label 29)).right r6)

#print axioms pieceG31
#print axioms Bounds.pieceG31


section

variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_G3 (k : Source x Y T V W P L) (t : K) :
    t*(termG3 V W P L-(1/12*x.y 29*x.f))=
      pieceG30 t x+pieceG31 t x := by
  unfold termG3
  rw [k.l6,k.l7,k.solveL9,k.p9,k.solveV2,k.solveV3,k.solveV4,k.solveV5,k.solveV6,k.solveV7,k.solveW2,k.solveW3]
  unfold pieceG30 pieceG31
  ring

theorem Bounds.decays_G3 (t : K) (ht : v t=A) (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 2 B (t*(termG3 V W P L-(1/12*x.y 29*x.f))) := by
  rw [k.equation_G3]
  exact (h.pieceG30 t ht).add (h.pieceG31 t ht)

#print axioms Source.equation_G3
#print axioms Bounds.decays_G3

end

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
def pieceS30 (x : Raw K) :=
  1*1*x.y 29*x.y 24*(3/4)
    +1*x.d*x.y 25*(2)
    +(x.a^2)*1*x.y 29*x.y 28*(3)
    +(x.a^2)*1*x.y 25*(3)
    +(x.a*x.e)*(3)
    +(x.a*x.z)*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(119/512)
    +(x.a*x.z)*1*x.y 29*x.y 26*(1/2)
    +(x.a*x.z)*1*x.y 28*x.y 27*(2)
    -1*1*x.y 21
    -1*x.d*x.y 29*x.y 28*(7/4)
    -(x.a^2)*(x.a^2)*x.y 29*(5/2)
    -(x.a^2)*x.d*x.y 29*(15)
    -(x.a*x.z)*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(23/64)
    -(x.a*x.z)*1*x.y 30*x.y 29*x.y 28*(49/32)
    -(x.a*x.z)*1*x.y 23
    -(x.a*x.z)*x.a*x.y 30*x.y 30*x.y 29*x.z*(23/32)
    -(x.a*x.z)*x.a*x.y 30*x.y 27*x.z

theorem Bounds.pieceS30 (h : Bounds v μ A B x) :
    Decays v μ 2 B (pieceS30 x) := by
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
  have r0 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have r1 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have r2 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r3 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have r4 : v (5/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 2 (by decide) (by decide)
  have r5 : v (15:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 15 (by decide)).le
  have r6 : v (119/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 119 512 (by decide) (by decide)
  have r7 : v (23/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 64 (by decide) (by decide)
  have r8 : v (49/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 32 (by decide) (by decide)
  have r9 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have r10 : v (23/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 32 (by decide) (by decide)
  exact (((((((((((((((((((w0).right (h.label 29)).right (h.label 24)).right r0).add
    (((w1).right (h.label 25)).right r2)).add
    ((((w2).right (h.label 29)).right (h.label 28)).right r3)).add
    (((w2).right (h.label 25)).right r3)).add
    ((w5).right r3)).add
    ((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r6)).add
    ((((w6).right (h.label 29)).right (h.label 26)).right r9)).add
    ((((w6).right (h.label 28)).right (h.label 27)).right r2)).sub
    ((w0).right (h.label 21))).sub
    ((((w1).right (h.label 29)).right (h.label 28)).right r1)).sub
    (((w3).right (h.label 29)).right r4)).sub
    (((w4).right (h.label 29)).right r5)).sub
    (((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r7)).sub
    (((((w6).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r8)).sub
    ((w6).right (h.label 23))).sub
    ((((((w7).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r10)).sub
    ((((w7).right (h.label 30)).right (h.label 27)).right h.z.le)

#print axioms pieceS30
#print axioms Bounds.pieceS30

def pieceS31 (x : Raw K) :=
  (x.a*x.z)*(x.a^2)*x.y 30*x.y 29*(239/24)
    +(x.a*x.z)*x.d*x.y 30*x.y 29*(7/2)
    +x.b*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(5/32)
    +x.b*1*1*x.y 28*x.y 28*(10)
    +x.b*1*1*x.y 24*(8)
    +x.b*x.a*1*x.y 30*x.y 28*x.z*(119/4)
    +x.b*x.a*1*x.y 26*x.z*(2)
    +x.b*(x.a^2)*1*x.y 28*(102)
    +x.b*(x.a^2)*x.a*x.y 30*x.z*(107)
    -(x.a*x.z)*(x.a^2)*x.y 27*(17/3)
    -(x.a*x.z)*x.d*x.y 27*(4)
    -x.b*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(51/16)
    -x.b*1*1*x.y 30*x.y 26*x.z*x.z*(11/2)
    -x.b*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(595/64)
    -x.b*x.a*x.d*x.y 30*x.z*(171/2)
    -x.b*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(105/8)
    -x.b*(x.a^2)*(x.a^2)*(248)

theorem Bounds.pieceS31 (h : Bounds v μ A B x) :
    Decays v μ 2 B (pieceS31 x) := by
  obtain ⟨d0,_,_,_,d4,_,_,_,_⟩ := h.secondary
  obtain ⟨s0,s1,s2,s3,_,_,_⟩ := h.small
  have w0 := (d4).extend s2
  have w1 := (d4).extend s3
  have w2 := ((d0).extend h.posB s0).extend s0
  have w3 := ((d0).extend h.posB s1).extend s0
  have w4 := ((d0).extend h.posB s1).extend s3
  have w5 := ((d0).extend h.posB s2).extend s0
  have w6 := ((d0).extend h.posB s2).extend s1
  have w7 := ((d0).extend h.posB s2).extend s2
  have r0 : v (239/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 239 24 (by decide) (by decide)
  have r1 : v (17/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 17 3 (by decide) (by decide)
  have r2 : v (7/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 2 (by decide) (by decide)
  have r3 : v (4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 4 (by decide)).le
  have r4 : v (5/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 32 (by decide) (by decide)
  have r5 : v (51/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 51 16 (by decide) (by decide)
  have r6 : v (11/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 2 (by decide) (by decide)
  have r7 : v (10:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 10 (by decide)).le
  have r8 : v (8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 8 (by decide)).le
  have r9 : v (595/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 595 64 (by decide) (by decide)
  have r10 : v (119/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 119 4 (by decide) (by decide)
  have r11 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r12 : v (171/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 171 2 (by decide) (by decide)
  have r13 : v (105/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 105 8 (by decide) (by decide)
  have r14 : v (102:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 102 (by decide)).le
  have r15 : v (107:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 107 (by decide)).le
  have r16 : v (248:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 248 (by decide)).le
  exact (((((((((((((((((((w0).right (h.label 30)).right (h.label 29)).right r0).add
    ((((w1).right (h.label 30)).right (h.label 29)).right r2)).add
    ((((((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r4)).add
    ((((w2).right (h.label 28)).right (h.label 28)).right r7)).add
    (((w2).right (h.label 24)).right r8)).add
    (((((w3).right (h.label 30)).right (h.label 28)).right h.z.le).right r10)).add
    ((((w3).right (h.label 26)).right h.z.le).right r11)).add
    (((w5).right (h.label 28)).right r14)).add
    ((((w6).right (h.label 30)).right h.z.le).right r15)).sub
    (((w0).right (h.label 27)).right r1)).sub
    (((w1).right (h.label 27)).right r3)).sub
    (((((((w2).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r5)).sub
    ((((((w2).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r6)).sub
    ((((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r9)).sub
    ((((w4).right (h.label 30)).right h.z.le).right r12)).sub
    ((((((w5).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r13)).sub
    ((w7).right r16)

#print axioms pieceS31
#print axioms Bounds.pieceS31

def pieceS32 (x : Raw K) :=
  x.b*(x.a*x.f)*(38)
    +x.b*x.d*1*x.y 30*x.y 30*x.z*x.z*(711/32)
    +x.b*x.d*x.d*(102)
    +x.b*x.f*x.y 30*x.z*(3/2)
    +(x.f*x.z)*x.y 27*(2/3)
    +x.g*1*x.y 28*(2)
    +x.g*x.a*x.y 30*x.z*(9/4)
    +x.z*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*(287/768)
    +x.z*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*(707/768)
    -x.b*(x.a^2)*x.d*(306)
    -x.b*x.d*1*x.y 28*(72)
    -x.e*x.y 30*x.z*(1/4)
    -(x.f*x.z)*x.y 30*x.y 29*(7/12)
    -x.g*1*x.y 30*x.y 30*x.z*x.z*(9/16)
    -x.g*(x.a^2)*(6)
    -x.g*x.d*(6)
    -x.z*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*(8645/24576)

theorem Bounds.pieceS32 (h : Bounds v μ A B x) :
    Decays v μ 2 B (pieceS32 x) := by
  obtain ⟨d0,d1,_,_,_,d5,d6,_,d8⟩ := h.secondary
  obtain ⟨s0,s1,s2,s3,s4,s5,_⟩ := h.small
  have w0 := ((d0).extend h.posB s2).extend s3
  have w1 := (d0).extend h.posB s5
  have w2 := ((d0).extend h.posB s3).extend s0
  have w3 := ((d0).extend h.posB s3).extend s3
  have w4 := (d0).extend h.posB s4
  have w5 := d8
  have w6 := d6
  have w7 := (d1).extend h.posB s0
  have w8 := (d1).extend h.posB s1
  have w9 := (d1).extend h.posB s2
  have w10 := (d1).extend h.posB s3
  have w11 := (d5).extend s0
  have r0 : v (306:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 306 (by decide)).le
  have r1 : v (38:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 38 (by decide)).le
  have r2 : v (711/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 711 32 (by decide) (by decide)
  have r3 : v (72:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 72 (by decide)).le
  have r4 : v (102:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 102 (by decide)).le
  have r5 : v (3/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have r6 : v (1/4:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 4 (by decide) (by decide)
  have r7 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r8 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r9 : v (9/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 16 (by decide) (by decide)
  have r10 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r11 : v (9/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 4 (by decide) (by decide)
  have r12 : v (6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have r13 : v (8645/24576:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 8645 24576 (by decide) (by decide)
  have r14 : v (287/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 287 768 (by decide) (by decide)
  have r15 : v (707/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 707 768 (by decide) (by decide)
  exact (((((((((((((((((w1).right r1).add
    ((((((w2).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r2)).add
    ((w3).right r4)).add
    ((((w4).right (h.label 30)).right h.z.le).right r5)).add
    (((w6).right (h.label 27)).right r8)).add
    (((w7).right (h.label 28)).right r10)).add
    ((((w8).right (h.label 30)).right h.z.le).right r11)).add
    (((((((((w11).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r14)).add
    (((((((w11).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right r15)).sub
    ((w0).right r0)).sub
    (((w2).right (h.label 28)).right r3)).sub
    ((((w5).right (h.label 30)).right h.z.le).right r6)).sub
    ((((w6).right (h.label 30)).right (h.label 29)).right r7)).sub
    ((((((w7).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r9)).sub
    ((w9).right r12)).sub
    ((w10).right r12)).sub
    ((((((((((w11).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right r13)

#print axioms pieceS32
#print axioms Bounds.pieceS32

def pieceS33 (x : Raw K) :=
  x.z*1*x.y 30*x.y 23*x.z*(3/4)
    +x.z*1*x.y 27*x.y 26*x.z*(2/3)
    +x.z*x.d*x.y 30*x.y 30*x.y 29*x.z*(105/64)
    -x.z*1*x.y 30*x.y 30*x.y 25*x.z*(27/64)
    -x.z*1*x.y 30*x.y 29*x.y 26*x.z*(119/96)
    -x.z*1*x.y 30*x.y 28*x.y 27*x.z*(7/12)
    -x.z*x.d*x.y 30*x.y 27*x.z*(7/4)

theorem Bounds.pieceS33 (h : Bounds v μ A B x) :
    Decays v μ 2 B (pieceS33 x) := by
  obtain ⟨_,_,_,_,_,d5,_,_,_⟩ := h.secondary
  obtain ⟨s0,_,_,s3,_,_,_⟩ := h.small
  have w0 := (d5).extend s0
  have w1 := (d5).extend s3
  have r0 : v (27/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 64 (by decide) (by decide)
  have r1 : v (119/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 119 96 (by decide) (by decide)
  have r2 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have r3 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have r4 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have r5 : v (105/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 105 64 (by decide) (by decide)
  have r6 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  exact ((((((((((w0).right (h.label 30)).right (h.label 23)).right h.z.le).right r3).add
    (((((w0).right (h.label 27)).right (h.label 26)).right h.z.le).right r4)).add
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r5)).sub
    ((((((w0).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right r0)).sub
    ((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right r1)).sub
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right r2)).sub
    (((((w1).right (h.label 30)).right (h.label 27)).right h.z.le).right r6)

#print axioms pieceS33
#print axioms Bounds.pieceS33


section

variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_S3 (k : Source x Y T V W P L) :
    termS3 V W P L-(3/4*x.y 29*x.a*x.f)=
      pieceS30 x+pieceS31 x+pieceS32 x+pieceS33 x := by
  unfold termS3
  rw [k.solveL11,k.l6,k.solveL8,k.solveL9,k.p9,k.solveV2,k.solveV3,k.solveV5,k.solveW2,k.solveW3]
  unfold pieceS30 pieceS31 pieceS32 pieceS33
  ring

theorem Bounds.decays_S3 (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 2 B (termS3 V W P L-(3/4*x.y 29*x.a*x.f)) := by
  rw [k.equation_S3]
  exact (((h.pieceS30).add h.pieceS31).add h.pieceS32).add h.pieceS33

#print axioms Source.equation_S3
#print axioms Bounds.decays_S3

end
def pieceD50 (x : Raw K) :=
  1*1*x.y 29*x.y 24*(3/8)
    +1*x.d*x.y 25
    +(x.a^2)*1*x.y 25*(9/2)
    +(x.a*x.e)*(9/2)
    +(x.a*x.z)*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(497/512)
    +(x.a*x.z)*1*x.y 30*x.y 25*(11/8)
    +(x.a*x.z)*1*x.y 29*x.y 26*(11/8)
    +(x.a*x.z)*1*x.y 28*x.y 27
    +(x.a*x.z)*x.a*x.y 30*x.y 30*x.y 29*x.z*(395/128)
    -1*1*x.y 21*(1/2)
    -1*x.d*x.y 29*x.y 28*(7/8)
    -(x.a^2)*1*x.y 29*x.y 28*(9/8)
    -(x.a^2)*(x.a^2)*x.y 29*(35/4)
    -(x.a^2)*x.d*x.y 29*(15/2)
    -(x.a*x.z)*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(35/32)
    -(x.a*x.z)*1*x.y 30*x.y 29*x.y 28*(63/32)
    -(x.a*x.z)*1*x.y 23*(2)

theorem Bounds.pieceD50 (h : Bounds v μ A B x) :
    Decays v μ 2 B (pieceD50 x) := by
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
  have r3 : v (9/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 8 (by decide) (by decide)
  have r4 : v (9/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 2 (by decide) (by decide)
  have r5 : v (35/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 4 (by decide) (by decide)
  have r6 : v (15/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 2 (by decide) (by decide)
  have r7 : v (497/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 497 512 (by decide) (by decide)
  have r8 : v (35/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 32 (by decide) (by decide)
  have r9 : v (63/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 63 32 (by decide) (by decide)
  have r10 : v (11/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11 8 (by decide) (by decide)
  have r11 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r12 : v (395/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 395 128 (by decide) (by decide)
  exact (((((((((((((((((((w0).right (h.label 29)).right (h.label 24)).right r1).add
    ((w1).right (h.label 25))).add
    (((w2).right (h.label 25)).right r4)).add
    ((w5).right r4)).add
    ((((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right r7)).add
    ((((w6).right (h.label 30)).right (h.label 25)).right r10)).add
    ((((w6).right (h.label 29)).right (h.label 26)).right r10)).add
    (((w6).right (h.label 28)).right (h.label 27))).add
    ((((((w7).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r12)).sub
    (((w0).right (h.label 21)).right r0)).sub
    ((((w1).right (h.label 29)).right (h.label 28)).right r2)).sub
    ((((w2).right (h.label 29)).right (h.label 28)).right r3)).sub
    (((w3).right (h.label 29)).right r5)).sub
    (((w4).right (h.label 29)).right r6)).sub
    (((((((w6).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right r8)).sub
    (((((w6).right (h.label 30)).right (h.label 29)).right (h.label 28)).right r9)).sub
    (((w6).right (h.label 23)).right r11)

#print axioms pieceD50
#print axioms Bounds.pieceD50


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
def pieceD51 (x : Raw K) :=
  (x.a*x.z)*(x.a^2)*x.y 30*x.y 29*(199/24)
    +(x.a*x.z)*x.d*x.y 27
    +x.b*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(189/64)
    +x.b*1*1*x.y 24*(9)
    +x.b*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(105/64)
    +x.b*x.a*1*x.y 26*x.z*(9)
    +x.b*(x.a^2)*1*x.y 30*x.y 30*x.z*x.z*(495/16)
    -(x.a*x.z)*x.a*x.y 30*x.y 27*x.z*(17/4)
    -(x.a*x.z)*(x.a^2)*x.y 27*(22/3)
    -(x.a*x.z)*x.d*x.y 30*x.y 29*(7/8)
    -x.b*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(1575/2048)
    -x.b*1*1*x.y 30*x.y 26*x.z*x.z*(45/8)
    -x.b*x.a*1*x.y 30*x.y 28*x.z*(21/4)
    -x.b*x.a*x.d*x.y 30*x.z*(9)
    -x.b*(x.a^2)*1*x.y 28*(99)
    -x.b*(x.a^2)*x.a*x.y 30*x.z*(99)
    -x.b*(x.a^2)*(x.a^2)*(414)

theorem Bounds.pieceD51 (h : Bounds v μ A B x) :
    Decays v μ 2 B (pieceD51 x) := by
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
  have w8 := ((d0).extend h.posB s2).extend s2
  have r0 : v (17/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 17 4 (by decide) (by decide)
  have r1 : v (199/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 199 24 (by decide) (by decide)
  have r2 : v (22/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 22 3 (by decide) (by decide)
  have r3 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have r4 : v (1575/2048:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1575 2048 (by decide) (by decide)
  have r5 : v (189/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 189 64 (by decide) (by decide)
  have r6 : v (45/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 45 8 (by decide) (by decide)
  have r7 : v (9:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 9 (by decide)).le
  have r8 : v (105/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 105 64 (by decide) (by decide)
  have r9 : v (21/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 4 (by decide) (by decide)
  have r10 : v (495/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 495 16 (by decide) (by decide)
  have r11 : v (99:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 99 (by decide)).le
  have r12 : v (414:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 414 (by decide)).le
  exact (((((((((((((((((((w1).right (h.label 30)).right (h.label 29)).right r1).add
    ((w2).right (h.label 27))).add
    (((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 28)).right h.z.le).right h.z.le).right r5)).add
    (((w3).right (h.label 24)).right r7)).add
    ((((((((w4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right r8)).add
    ((((w4).right (h.label 26)).right h.z.le).right r7)).add
    ((((((w6).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r10)).sub
    (((((w0).right (h.label 30)).right (h.label 27)).right h.z.le).right r0)).sub
    (((w1).right (h.label 27)).right r2)).sub
    ((((w2).right (h.label 30)).right (h.label 29)).right r3)).sub
    ((((((((((w3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right r4)).sub
    ((((((w3).right (h.label 30)).right (h.label 26)).right h.z.le).right h.z.le).right r6)).sub
    (((((w4).right (h.label 30)).right (h.label 28)).right h.z.le).right r9)).sub
    ((((w5).right (h.label 30)).right h.z.le).right r7)).sub
    (((w6).right (h.label 28)).right r11)).sub
    ((((w7).right (h.label 30)).right h.z.le).right r11)).sub
    ((w8).right r12)

#print axioms pieceD51
#print axioms Bounds.pieceD51

def pieceD52 (x : Raw K) :=
  x.b*(x.a^2)*x.d*(252)
    +x.b*x.d*1*x.y 30*x.y 30*x.z*x.z*(99/16)
    +x.b*x.d*x.d*(36)
    +x.e*x.y 30*x.z*(3/16)
    +(x.f*x.z)*x.y 30*x.y 29*(1/32)
    +x.g*1*x.y 28*(2)
    +x.g*x.a*x.y 30*x.z*(3/4)
    +x.z*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*(103/768)
    +x.z*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*(581/1536)
    -x.b*(x.a*x.f)*(6)
    -x.b*x.d*1*x.y 28*(21)
    -x.b*x.f*x.y 30*x.z*(1/4)
    -x.g*1*x.y 30*x.y 30*x.z*x.z*(39/64)
    -x.g*(x.a^2)*(15)
    -x.g*x.d*(6)
    -x.z*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*(6209/49152)
    -x.z*1*x.y 30*x.y 30*x.y 25*x.z*(15/128)

theorem Bounds.pieceD52 (h : Bounds v μ A B x) :
    Decays v μ 2 B (pieceD52 x) := by
  obtain ⟨d0,d1,_,_,_,d5,d6,_,d8⟩ := h.secondary
  obtain ⟨s0,s1,s2,s3,s4,s5,_⟩ := h.small
  have w0 := ((d0).extend h.posB s2).extend s3
  have w1 := (d0).extend h.posB s5
  have w2 := ((d0).extend h.posB s3).extend s0
  have w3 := ((d0).extend h.posB s3).extend s3
  have w4 := (d0).extend h.posB s4
  have w5 := d8
  have w6 := d6
  have w7 := (d1).extend h.posB s0
  have w8 := (d1).extend h.posB s1
  have w9 := (d1).extend h.posB s2
  have w10 := (d1).extend h.posB s3
  have w11 := (d5).extend s0
  have r0 : v (252:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 252 (by decide)).le
  have r1 : v (6:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have r2 : v (99/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 99 16 (by decide) (by decide)
  have r3 : v (21:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 21 (by decide)).le
  have r4 : v (36:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 36 (by decide)).le
  have r5 : v (1/4:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 4 (by decide) (by decide)
  have r6 : v (3/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 16 (by decide) (by decide)
  have r7 : v (1/32:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 32 (by decide) (by decide)
  have r8 : v (39/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 39 64 (by decide) (by decide)
  have r9 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have r10 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have r11 : v (15:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 15 (by decide)).le
  have r12 : v (6209/49152:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 6209 49152 (by decide) (by decide)
  have r13 : v (103/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 103 768 (by decide) (by decide)
  have r14 : v (581/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 581 1536 (by decide) (by decide)
  have r15 : v (15/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 128 (by decide) (by decide)
  exact (((((((((((((((((w0).right r0).add
    ((((((w2).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r2)).add
    ((w3).right r4)).add
    ((((w5).right (h.label 30)).right h.z.le).right r6)).add
    ((((w6).right (h.label 30)).right (h.label 29)).right r7)).add
    (((w7).right (h.label 28)).right r9)).add
    ((((w8).right (h.label 30)).right h.z.le).right r10)).add
    (((((((((w11).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.z.le).right h.z.le).right h.z.le).right r13)).add
    (((((((w11).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.z.le).right r14)).sub
    ((w1).right r1)).sub
    (((w2).right (h.label 28)).right r3)).sub
    ((((w4).right (h.label 30)).right h.z.le).right r5)).sub
    ((((((w7).right (h.label 30)).right (h.label 30)).right h.z.le).right h.z.le).right r8)).sub
    ((w9).right r11)).sub
    ((w10).right r1)).sub
    ((((((((((w11).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right h.z.le).right h.z.le).right r12)).sub
    ((((((w11).right (h.label 30)).right (h.label 30)).right (h.label 25)).right h.z.le).right r15)

#print axioms pieceD52
#print axioms Bounds.pieceD52

def pieceD53 (x : Raw K) :=
  x.z*1*x.y 30*x.y 23*x.z*(1/4)
    +x.z*1*x.y 27*x.y 26*x.z*(1/3)
    +x.z*x.d*x.y 30*x.y 30*x.y 29*x.z*(77/128)
    -x.z*1*x.y 30*x.y 29*x.y 26*x.z*(101/192)
    -x.z*1*x.y 30*x.y 28*x.y 27*x.z*(7/24)
    -x.z*x.d*x.y 30*x.y 27*x.z*(5/8)

theorem Bounds.pieceD53 (h : Bounds v μ A B x) :
    Decays v μ 2 B (pieceD53 x) := by
  obtain ⟨_,_,_,_,_,d5,_,_,_⟩ := h.secondary
  obtain ⟨s0,_,_,s3,_,_,_⟩ := h.small
  have w0 := (d5).extend s0
  have w1 := (d5).extend s3
  have r0 : v (101/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 101 192 (by decide) (by decide)
  have r1 : v (7/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  have r2 : v (1/4:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 4 (by decide) (by decide)
  have r3 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have r4 : v (77/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 77 128 (by decide) (by decide)
  have r5 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  exact (((((((((w0).right (h.label 30)).right (h.label 23)).right h.z.le).right r2).add
    (((((w0).right (h.label 27)).right (h.label 26)).right h.z.le).right r3)).add
    ((((((w1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.z.le).right r4)).sub
    ((((((w0).right (h.label 30)).right (h.label 29)).right (h.label 26)).right h.z.le).right r0)).sub
    ((((((w0).right (h.label 30)).right (h.label 28)).right (h.label 27)).right h.z.le).right r1)).sub
    (((((w1).right (h.label 30)).right (h.label 27)).right h.z.le).right r5)

#print axioms pieceD53
#print axioms Bounds.pieceD53


section

variable [CharZero K] {Y T V W P L : ℕ→K}

theorem Source.equation_D5 (k : Source x Y T V W P L) :
    termD5 V W P L-(3/4*x.y 29*x.a*x.f)=
      pieceD50 x+pieceD51 x+pieceD52 x+pieceD53 x := by
  unfold termD5
  rw [k.solveL11,k.l6,k.l7,k.solveL8,k.solveL9,k.p9,k.solveV3,k.solveW2,k.solveW3,k.solveW4]
  unfold pieceD50 pieceD51 pieceD52 pieceD53
  ring

theorem Bounds.decays_D5 (h : Bounds v μ A B x) (k : Source x Y T V W P L) :
    Decays v μ 2 B (termD5 V W P L-(3/4*x.y 29*x.a*x.f)) := by
  rw [k.equation_D5]
  exact (((h.pieceD50).add h.pieceD51).add h.pieceD52).add h.pieceD53

#print axioms Source.equation_D5
#print axioms Bounds.decays_D5

end

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Upper
