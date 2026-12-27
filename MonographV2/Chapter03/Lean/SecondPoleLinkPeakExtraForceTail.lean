import SecondPoleLinkPeakExtraForceFirst
import SecondPoleLinkPeakExtraD0Terms3
import SecondPoleLinkPeakExtraOcticNarrow

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}

open Window
namespace Force
variable {e : K} {Z : Γ}
open Upper

theorem Exchanged.boundblockd06 (h : Exchanged v e x) :
    Minor v e 1 (blockd06 x) := by
  have p0 := factor (h.b.trans h.small) h.toCommon.unit h.toCommon.unit
  have p1 := factor (h.b.trans h.small) h.d h.toCommon.unit
  have p2 := factor (h.b.trans h.small) h.d h.d
  have p3 := factor (h.b.trans h.small) h.f h.toCommon.unit
  have q0 : v (101:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 101 (by decide)).le
  have q1 : v (7:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 7 (by decide)).le
  have q2 : v (1039/6:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 1039 6 (by decide) (by decide)
  have q3 : v (255:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 255 (by decide)).le
  have q4 : v (467/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 467 2 (by decide) (by decide)
  have q5 : v (1425/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 1425 8 (by decide) (by decide)
  have q6 : v (780:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 780 (by decide)).le
  have q7 : v (1803/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 1803 32 (by decide) (by decide)
  have q8 : v (19/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 19 2 (by decide) (by decide)
  have q9 : v (10465/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 10465 192 (by decide) (by decide)
  have q10 : v (28/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 28 3 (by decide) (by decide)
  have q11 : v (450:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 450 (by decide)).le
  have q12 : v (375/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 375 32 (by decide) (by decide)
  have q13 : v (214/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 214 3 (by decide) (by decide)
  have q14 : v (740:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 740 (by decide)).le
  have q15 : v (570:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 570 (by decide)).le
  have q16 : v (75/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 75 8 (by decide) (by decide)
  apply put ((((((((((((((((((((((p0).right h.a.le).right h.a.le).right (h.label 28)).right (h.label 28)).right q0).add
    (((((p0).right h.a.le).right h.a.le).right (h.label 24)).right q1)).add
    ((((((((p0).right h.a.le).right h.a.le).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 28)).right q2)).add
    (((((((p0).right h.a.le).right h.a.le).right h.a.le).right h.a.le).right (h.label 28)).right q3)).add
    (((((((((p0).right h.a.le).right h.a.le).right h.a.le).right h.a.le).right h.a.le).right h.z.le).right (h.label 30)).right q4)).add
    ((((((((p1).right h.a.le).right h.a.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right q5)).add
    ((((p2).right h.a.le).right h.a.le).right q6)).sub
    (((((((((p0).right h.a.le).right h.a.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 28)).right q7)).sub
    ((((((((p0).right h.a.le).right h.a.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 26)).right q8)).sub
    (((((((((((p0).right h.a.le).right h.a.le).right h.a.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q9)).sub
    (((((((p0).right h.a.le).right h.a.le).right h.a.le).right h.z.le).right (h.label 26)).right q10)).sub
    (((((((p1).right h.a.le).right h.a.le).right h.a.le).right h.z.le).right (h.label 30)).right q11)).sub
    ((((((((((p0).right h.a.le).right h.a.le).right h.a.le).right h.a.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right q12)).sub
    ((((((((p0).right h.a.le).right h.a.le).right h.a.le).right h.a.le).right h.a.le).right h.a.le).right q13)).sub
    ((((((p1).right h.a.le).right h.a.le).right h.a.le).right h.a.le).right q14)).sub
    (((((p1).right h.a.le).right h.a.le).right (h.label 28)).right q15)).sub
    (((((((p3).right h.a.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right q16))
  unfold blockd06
  ring

#print axioms Exchanged.boundblockd06

theorem Exchanged.boundblockd07 (h : Exchanged v e x) :
    Minor v e 1 (blockd07 x) := by
  have p0 := factor (h.b.trans h.small) h.f h.toCommon.unit
  have p1 := factor (h.b.trans h.small) h.d h.toCommon.unit
  have p2 := factor (h.b.trans h.small) h.d h.d
  have p3 := factor (h.b.trans h.small) h.f h.f
  have p4 := factor h.z h.f h.d
  have p5 := factor (h.b.trans h.small) h.f h.d
  have p6 := triple h.right h.d
  have q0 : v (30:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 30 (by decide)).le
  have q1 : v (25:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 25 (by decide)).le
  have q2 : v (200/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 200 3 (by decide) (by decide)
  have q3 : v (299/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 299 32 (by decide) (by decide)
  have q4 : v (5/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 4 (by decide) (by decide)
  have q5 : v (45:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 45 (by decide)).le
  have q6 : v (7/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 7 12 (by decide) (by decide)
  have q7 : v (5/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 3 (by decide) (by decide)
  have q8 : v (80:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 80 (by decide)).le
  have q9 : v (1425/1024:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 1425 1024 (by decide) (by decide)
  have q10 : v (16:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 16 (by decide)).le
  have q11 : v (2:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have q12 : v (225/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 225 16 (by decide) (by decide)
  have q13 : v (40:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 40 (by decide)).le
  have q14 : v (35/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 35 192 (by decide) (by decide)
  have q15 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 2 3 (by decide) (by decide)
  apply put ((((((((((((((((((((p0).right h.a.le).right (h.label 28)).right q0).add
    ((((((p0).right h.a.le).right h.a.le).right h.z.le).right (h.label 30)).right q1)).add
    (((((p0).right h.a.le).right h.a.le).right h.a.le).right q2)).add
    (((((((p1).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 28)).right q3)).add
    ((((((p1).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 26)).right q4)).add
    (((p2).right (h.label 28)).right q5)).add
    (((((p0).right h.z.le).right (h.label 30)).right (h.label 28)).right q6)).add
    ((p3).right q7)).add
    ((((p4).right (h.label 30)).right (h.label 29)).right q6)).sub
    (((p5).right h.a.le).right q8)).sub
    ((((((((((p1).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q9)).sub
    ((((p1).right (h.label 28)).right (h.label 28)).right q10)).sub
    (((p1).right (h.label 24)).right q11)).sub
    ((((((p2).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right q12)).sub
    ((p6).right q13)).sub
    ((((((((p0).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q14)).sub
    ((((p0).right h.z.le).right (h.label 26)).right q15))
  unfold blockd07
  ring

#print axioms Exchanged.boundblockd07

theorem Exchanged.boundblockd08 (h : Exchanged v e x) :
    Minor v e 1 (blockd08 x) := by
  have p0 := factor h.g h.toCommon.unit h.toCommon.unit
  have p1 := factor h.g h.d h.toCommon.unit
  have p2 := factor h.z h.f h.d
  have q0 : v (125/1024:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 125 1024 (by decide) (by decide)
  have q1 : v (5/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 12 (by decide) (by decide)
  have q2 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 2 3 (by decide) (by decide)
  have q3 : v (5/6:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 6 (by decide) (by decide)
  have q4 : v (2:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have q5 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 21 32 (by decide) (by decide)
  have q6 : v (61/96:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 61 96 (by decide) (by decide)
  have q7 : v (25/96:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 25 96 (by decide) (by decide)
  have q8 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 2 (by decide) (by decide)
  have q9 : v (5/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 8 (by decide) (by decide)
  have q10 : v (4/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 4 3 (by decide) (by decide)
  have q11 : v (6:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  apply put ((((((((((((((((((((((((((p0).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q0).add
    ((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 26)).right q1)).add
    ((((p0).right (h.label 28)).right (h.label 28)).right q2)).add
    ((((((p0).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 28)).right q3)).add
    (((((p0).right h.a.le).right h.a.le).right (h.label 28)).right q4)).add
    (((((((p0).right h.a.le).right h.a.le).right h.a.le).right h.z.le).right (h.label 30)).right q4)).add
    ((((((p1).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right q5)).sub
    (((p2).right (h.label 27)).right q2)).sub
    (((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 28)).right q6)).sub
    (((p0).right (h.label 24)).right q2)).sub
    (((((((((p0).right h.a.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q7)).sub
    (((((p0).right h.a.le).right h.z.le).right (h.label 26)).right q2)).sub
    (((((p1).right h.a.le).right h.z.le).right (h.label 30)).right q8)).sub
    ((((((((p0).right h.a.le).right h.a.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right q9)).sub
    ((((((p0).right h.a.le).right h.a.le).right h.a.le).right h.a.le).right q10)).sub
    ((((p1).right h.a.le).right h.a.le).right q11)).sub
    (((p1).right (h.label 28)).right q4))
  unfold blockd08
  ring

#print axioms Exchanged.boundblockd08

theorem Exchanged.boundblockd09 (h : Exchanged v e x) :
    Minor v e 1 (blockd09 x) := by
  have p0 := factor h.g h.d h.d
  have p1 := factor h.z h.toCommon.unit h.toCommon.unit
  have q0 : v (2:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have q1 : v (43/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 43 48 (by decide) (by decide)
  have q2 : v (15/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 15 32 (by decide) (by decide)
  have q3 : v (970627/3145728:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 970627 3145728 (by decide) (by decide)
  have q4 : v (355/1024:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 355 1024 (by decide) (by decide)
  have q5 : v (4535/3072:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 4535 3072 (by decide) (by decide)
  have q6 : v (1211/768:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 1211 768 (by decide) (by decide)
  have q7 : v (1351/512:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 1351 512 (by decide) (by decide)
  have q8 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 2 3 (by decide) (by decide)
  have q9 : v (3/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 3 8 (by decide) (by decide)
  have q10 : v (10735/32768:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 10735 32768 (by decide) (by decide)
  have q11 : v (175945/98304:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 175945 98304 (by decide) (by decide)
  have q12 : v (595/1536:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 595 1536 (by decide) (by decide)
  have q13 : v (1873/1536:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 1873 1536 (by decide) (by decide)
  have q14 : v (251/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 251 192 (by decide) (by decide)
  have q15 : v (59/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 59 48 (by decide) (by decide)
  have q16 : v (283/96:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 283 96 (by decide) (by decide)
  apply put ((((((((((((((((((p0).right q0).add
    ((((((p1).right h.z.le).right (h.label 22)).right (h.label 30)).right (h.label 29)).right q1)).add
    ((((((p1).right h.z.le).right (h.label 21)).right (h.label 30)).right (h.label 30)).right q2)).add
    ((((((((((((((p1).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right q3)).add
    ((((((((((p1).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right q4)).add
    ((((((((((p1).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right q5)).add
    ((((((((((p1).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right q6)).add
    ((((((((p1).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right q7)).sub
    (((((p1).right h.z.le).right (h.label 22)).right (h.label 27)).right q8)).sub
    (((((p1).right h.z.le).right (h.label 19)).right (h.label 30)).right q9)).sub
    (((((((((((((p1).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right q10)).sub
    (((((((((((p1).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right q11)).sub
    (((((((((p1).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 23)).right q12)).sub
    (((((((p1).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 24)).right q13)).sub
    (((((((p1).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 25)).right q14)).sub
    (((((((((p1).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.label 26)).right q15)).sub
    (((((((p1).right h.z.le).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 26)).right q16))
  unfold blockd09
  ring

#print axioms Exchanged.boundblockd09

theorem Exchanged.boundblockd010 (h : Exchanged v e x) :
    Minor v e 1 (blockd010 x) := by
  have p0 := factor h.z h.toCommon.unit h.toCommon.unit
  have p1 := factor h.z h.d h.toCommon.unit
  have p2 := factor h.z h.d h.d
  have q0 : v (13/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 13 12 (by decide) (by decide)
  have q1 : v (11/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 11 12 (by decide) (by decide)
  have q2 : v (13/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 13 24 (by decide) (by decide)
  have q3 : v (4/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 4 3 (by decide) (by decide)
  have q4 : v (6209/24576:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 6209 24576 (by decide) (by decide)
  have q5 : v (15/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 15 64 (by decide) (by decide)
  have q6 : v (101/96:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 101 96 (by decide) (by decide)
  have q7 : v (7/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 7 12 (by decide) (by decide)
  have q8 : v (5/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 8 (by decide) (by decide)
  have q9 : v (19/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 19 12 (by decide) (by decide)
  have q10 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 2 3 (by decide) (by decide)
  have q11 : v (103/384:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 103 384 (by decide) (by decide)
  have q12 : v (581/768:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 581 768 (by decide) (by decide)
  have q13 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 2 (by decide) (by decide)
  have q14 : v (77/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 77 128 (by decide) (by decide)
  apply put ((((((((((((((((((((((p0).right h.z.le).right (h.label 30)).right (h.label 28)).right (h.label 23)).right q0).add
    ((((((p0).right h.z.le).right (h.label 30)).right (h.label 27)).right (h.label 24)).right q1)).add
    ((((((p0).right h.z.le).right (h.label 30)).right (h.label 26)).right (h.label 25)).right q1)).add
    ((((((p0).right h.z.le).right (h.label 29)).right (h.label 26)).right (h.label 26)).right q2)).add
    ((((((p0).right h.z.le).right (h.label 28)).right (h.label 27)).right (h.label 26)).right q3)).add
    ((((((((((p1).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right q4)).add
    ((((((p1).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 25)).right q5)).add
    ((((((p1).right h.z.le).right (h.label 30)).right (h.label 29)).right (h.label 26)).right q6)).add
    ((((((p1).right h.z.le).right (h.label 30)).right (h.label 28)).right (h.label 27)).right q7)).add
    (((((p2).right h.z.le).right (h.label 30)).right (h.label 27)).right q8)).sub
    (((((((p0).right h.z.le).right (h.label 30)).right (h.label 28)).right (h.label 28)).right (h.label 27)).right q9)).sub
    (((((p0).right h.z.le).right (h.label 26)).right (h.label 23)).right q10)).sub
    (((((((((p1).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right q11)).sub
    (((((((p1).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right q12)).sub
    (((((p1).right h.z.le).right (h.label 30)).right (h.label 23)).right q13)).sub
    (((((p1).right h.z.le).right (h.label 27)).right (h.label 26)).right q10)).sub
    ((((((p2).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 29)).right q14))
  unfold blockd010
  ring

#print axioms Exchanged.boundblockd010

theorem Exchanged.boundblockd011 (h : Exchanged v e x) :
    Minor v e 1 (blockd011 x) := by
  have p0 := factor h.z h.f h.toCommon.unit
  have q0 : v (9/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 9 64 (by decide) (by decide)
  have q1 : v (7/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 7 32 (by decide) (by decide)
  have q2 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 3 (by decide) (by decide)
  have q3 : v (203/1536:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 203 1536 (by decide) (by decide)
  have q4 : v (1/4:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 4 (by decide) (by decide)
  apply put ((((((((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 27)).right q0).add
    (((((p0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right q1)).add
    (((p0).right (h.label 23)).right q2)).sub
    ((((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right q3)).sub
    ((((p0).right (h.label 30)).right (h.label 25)).right q4)).sub
    ((((p0).right (h.label 29)).right (h.label 26)).right q4))
  unfold blockd011
  ring

#print axioms Exchanged.boundblockd011

end Force
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}

open Window
namespace Force
variable {e : K} {Z : Γ}

open Upper
variable [CharZero K]

theorem Direct.error (h : Direct v e x) (k : Upper.Source x Y T V W P L) :
    Minor v e (v x.z) (c0 V P+x.z*x.d^2*(x.y 26-7*x.y 30*x.y 28/8)) := by
  rw [k.equation_c0]
  apply put ((((h.boundblockc00.add h.boundblockc01).add h.boundblockc02).add
    h.boundblockc03).add h.boundblockc04)
  unfold blockc05
  ring

theorem Exchanged.error (h : Exchanged v e x) (k : Upper.Source x Y T V W P L) :
    Minor v e 1 (d0 V P-(-x.y 29/8)*x.f^2/3+x.d^2*(x.y 25-7*x.y 29*x.y 28/8)) := by
  rw [k.equation_d0]
  apply put ((((((((((((h.boundblockd00.add h.boundblockd01).add h.boundblockd02).add h.boundblockd03).add h.boundblockd04).add h.boundblockd05).add h.boundblockd06).add h.boundblockd07).add h.boundblockd08).add h.boundblockd09).add h.boundblockd010).add h.boundblockd011))
  ring

omit [CharZero K] in
theorem rescale {τ J u : K} (n : τ≠0) (m : μ≠0) (j : J≠0)
    (k : v μ*Z=v J) (t : v 3=1) (h : Minor v (μ/τ) Z u) :
    v (μ^3*(3*u)/J)<v τ^2 := by
  unfold Minor at h
  have p : 0<v τ := pos_of_ne_zero ((_root_.map_ne_zero v).mpr n)
  have l : 0<v μ := pos_of_ne_zero ((_root_.map_ne_zero v).mpr m)
  have b : 0<v J := pos_of_ne_zero ((_root_.map_ne_zero v).mpr j)
  rw [show μ^3*(3*u)/J=3*(τ^2*(μ*((μ/τ)^2*u)))/J by field_simp]
  rw [map_div₀,div_lt_iff₀ b,map_mul,t,one_mul,map_mul,map_pow,map_mul v μ,←k]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h l) (pow_pos p _)

theorem direct {A B τ : K} (k : Upper.Source x Y T V W P L) (t c s r : K)
    (h : Direct v (μ/τ) x) (n : τ≠0) (m : μ≠0) (ha : A≠0)
    (j : v μ*v x.z=v A) :
    let w := sample x μ t c s r A B
    v (μ^3*(3*(c0 V P))/A+3*w.L*w.d^2)<v τ^2 := by
  have ht : v 3=1 := by simpa only [Nat.cast_ofNat] using h.scalar 3 (by decide)
  have q := rescale n m ha j ht (h.error k)
  dsimp only [sample]
  rwa [show μ^3*(3*c0 V P)/A+3*(μ*x.z*(x.y 26-7*x.y 30*x.y 28/8)/A)*(μ*x.d)^2=
      μ^3*(3*(c0 V P+x.z*x.d^2*(x.y 26-7*x.y 30*x.y 28/8)))/A by ring]

theorem exchanged {A B τ : K} (k : Upper.Source x Y T V W P L) (t c s r : K)
    (h : Exchanged v (μ/τ) x) (n : τ≠0) (m : μ≠0) (ha : A≠0) (hb : B≠0)
    (j : v μ=v B) :
    let w := sample x μ t c s r A B
    v (μ^3*(3*(d0 V P))/B-w.P*w.f^2+3*w.Q*w.d^2)<v τ^2 := by
  have ht : v 3=1 := by simpa only [Nat.cast_ofNat] using h.scalar 3 (by decide)
  have q := rescale n m hb (by rw [mul_one,j] : v μ*1=v B) ht (h.error k)
  dsimp only [sample]
  rwa [show μ^3*(3*d0 V P)/B-μ*(-x.y 29/8)*A^2/B*(μ*x.f/A)^2+
      3*(μ*(x.y 25-7*x.y 29*x.y 28/8)/B)*(μ*x.d)^2=
      μ^3*(3*(d0 V P-(-x.y 29/8)*x.f^2/3+x.d^2*(x.y 25-7*x.y 29*x.y 28/8)))/B by
        field_simp]

#print axioms Direct.error
#print axioms Exchanged.error
#print axioms rescale
#print axioms direct
#print axioms exchanged
end Force
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
