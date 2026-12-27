import SecondPoleLinkPeakExtraBounds
import SecondPoleLinkPeakExtraMeasure
import SecondPoleLinkPeakExtraC0Terms1
import SecondPoleLinkPeakExtraD0Terms1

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


theorem put {a b : K} (h : Minor v e Z a) (eq : b=a) : Minor v e Z b := by rwa [eq]

theorem factor {a b c : K} (h : v a<Z) (b' : v (e*b)≤1) (c' : v (e*c)≤1) :
    Minor v e Z (a*b*c) := by
  unfold Minor
  rw [show e^2*(a*b*c)=a*(e*b)*(e*c) by ring,map_mul,map_mul v a]
  exact (mul_le_of_le_one_right zero_le c').trans_lt
    ((mul_le_of_le_one_right zero_le b').trans_lt h)

theorem spare {a b : K} (h : v a≤Z) (u : 0<Z) (s : v e<1) (b' : v (e*b)≤1) :
    Minor v e Z (a*b) := by
  unfold Minor
  rw [show e^2*(a*b)=e*a*(e*b) by ring,map_mul,map_mul v e a]
  exact (mul_le_of_le_one_right zero_le b').trans_lt
    ((mul_le_mul_of_nonneg_left h zero_le).trans_lt (mul_lt_of_lt_one_left u s))

theorem triple {a b : K} (h : v a<v e*Z) (b' : v (e*b)≤1) :
    Minor v e Z (a*b^3) := by
  have p : 0<v e := pos_of_ne_zero (fun z=>by rw [z,zero_mul] at h;exact not_lt_of_ge zero_le h)
  unfold Minor
  apply (mul_lt_mul_iff_right₀ p).mp
  rw [←map_mul,show e*(e^2*(a*b^3))=a*(e*b)^3 by ring,map_mul,map_pow]
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le b')).trans_lt h

structure Common (v : Valuation K Γ) (e : K) (x : Upper.Raw K) : Prop where
  scalar : ∀ n : ℕ, n≠0 → v (n:K)=1
  label : ∀ j, v (x.y j)≤1
  small : v e<1
  d : v (e*x.d)≤1
  z : v x.z<1

theorem Common.unit (h : Common v e x) : v (e*1)≤1 := by rw [mul_one];exact h.small.le

theorem Common.rat (h : Common v e x) (n m : ℕ) (hn : n≠0) (hm : m≠0) :
    v ((n:K)/(m:K))≤1 := by rw [map_div₀,h.scalar _ hn,h.scalar _ hm,div_one]

structure Direct (v : Valuation K Γ) (e : K) (x : Upper.Raw K) : Prop extends Common v e x where
  nz : 0<v x.z
  a : v x.a<v e*v x.z
  f : v x.f<v x.z

structure Exchanged (v : Valuation K Γ) (e : K) (x : Upper.Raw K) : Prop extends Common v e x where
  a : v x.a<1
  b : v x.b<v e
  f : v (e*x.f)≤1
  g : v x.g<1

theorem Direct.left (h : Direct v e x) : v x.a<v x.z :=
  h.a.trans_le (mul_le_of_le_one_left zero_le h.small.le)

theorem Direct.square (h : Direct v e x) : v (x.z*x.z)<v x.z := by
  rw [map_mul]
  exact mul_lt_of_lt_one_left h.nz h.z

theorem Exchanged.right (h : Exchanged v e x) : v x.b<v e*1 := by rw [mul_one];exact h.b

#print axioms put
#print axioms factor
#print axioms spare
#print axioms triple
#print axioms Common
#print axioms Common.unit
#print axioms Common.rat
#print axioms Direct
#print axioms Exchanged
#print axioms Direct.left
#print axioms Direct.square
#print axioms Exchanged.right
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

theorem Direct.boundblockc00 (h : Direct v e x) :
    Minor v e (v x.z) (blockc00 x) := by
  have p0 := factor h.left h.toCommon.unit h.toCommon.unit
  have p1 := factor h.left h.d h.toCommon.unit
  have q0 : v (10693/12288:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 10693 12288 (by decide) (by decide)
  have q1 : v (39/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 39 64 (by decide) (by decide)
  have q2 : v (7/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 7 12 (by decide) (by decide)
  have q3 : v (2:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have q4 : v (7475/16384:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 7475 16384 (by decide) (by decide)
  have q5 : v (47/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 47 8 (by decide) (by decide)
  have q6 : v (5/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 8 (by decide) (by decide)
  have q7 : v (615/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 615 64 (by decide) (by decide)
  have q8 : v (45875/393216:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 45875 393216 (by decide) (by decide)
  have q9 : v (23/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 23 48 (by decide) (by decide)
  have q10 : v (409/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 409 192 (by decide) (by decide)
  have q11 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 3 (by decide) (by decide)
  have q12 : v (835/256:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 835 256 (by decide) (by decide)
  have q13 : v (5/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 16 (by decide) (by decide)
  apply put ((((((((((((((((((p0).right (h.label 20)).add
    (((((((((((p0).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right q0)).add
    (((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 24)).right q1)).add
    (((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 28)).right (h.label 26)).right q2)).add
    (((((p0).right (h.label 28)).right (h.label 28)).right (h.label 28)).right q3)).add
    (((((((((((((p0).right (h.left.trans h.z).le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q4)).add
    (((((((p0).right (h.left.trans h.z).le).right h.z.le).right (h.label 30)).right (h.label 28)).right (h.label 28)).right q5)).add
    ((((((p0).right (h.left.trans h.z).le).right h.z.le).right (h.label 30)).right (h.label 24)).right q6)).add
    (((((((((p1).right (h.left.trans h.z).le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q7)).sub
    (((((p0).right h.z.le).right h.z.le).right (h.label 22)).right (h.label 30))).sub
    ((((((((((((((p0).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q8)).sub
    ((((((((((p0).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 26)).right q9)).sub
    ((((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 28)).right q10)).sub
    ((((((p0).right h.z.le).right h.z.le).right (h.label 26)).right (h.label 26)).right q11)).sub
    ((((((((((p0).right (h.left.trans h.z).le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right q12)).sub
    (((((((((p0).right (h.left.trans h.z).le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 26)).right q13)).sub
    (((((p0).right (h.left.trans h.z).le).right h.z.le).right (h.label 28)).right (h.label 26)))
  unfold blockc00
  ring

#print axioms Direct.boundblockc00

theorem Direct.boundblockc01 (h : Direct v e x) :
    Minor v e (v x.z) (blockc01 x) := by
  have p0 := factor h.left h.d h.toCommon.unit
  have p1 := factor h.left h.d h.d
  have p2 := factor h.left h.toCommon.unit h.toCommon.unit
  have q0 : v (3:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have q1 : v (75/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 75 2 (by decide) (by decide)
  have q2 : v (37/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 37 3 (by decide) (by decide)
  have q3 : v (511/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 511 24 (by decide) (by decide)
  have q4 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 2 3 (by decide) (by decide)
  have q5 : v (365/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 365 32 (by decide) (by decide)
  have q6 : v (12:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 12 (by decide)).le
  have q7 : v (123/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 123 4 (by decide) (by decide)
  have q8 : v (965/2048:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 965 2048 (by decide) (by decide)
  have q9 : v (227/96:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 227 96 (by decide) (by decide)
  have q10 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 3 (by decide) (by decide)
  have q11 : v (3985/768:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 3985 768 (by decide) (by decide)
  have q12 : v (125/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 125 2 (by decide) (by decide)
  have q13 : v (5:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 5 (by decide)).le
  have q14 : v (15/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 15 4 (by decide) (by decide)
  have q15 : v (10/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 10 3 (by decide) (by decide)
  apply put (((((((((((((((((((((p0).right (h.left.trans h.z).le).right h.z.le).right (h.label 26)).right q0).add
    (((((p1).right (h.left.trans h.z).le).right h.z.le).right (h.label 30)).right q1)).add
    ((((((p2).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.label 28)).right (h.label 28)).right q2)).add
    ((((((((p2).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right h.z.le).right (h.label 30)).right (h.label 28)).right q3)).add
    (((((((p2).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right h.z.le).right (h.label 26)).right q4)).add
    ((((((((((p2).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right q5)).add
    ((((((p0).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right q6)).sub
    ((((((p0).right (h.left.trans h.z).le).right h.z.le).right (h.label 30)).right (h.label 28)).right q7)).sub
    ((((((((((((p2).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q8)).sub
    (((((((((p2).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 28)).right q9)).sub
    ((((((((p2).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 26)).right q4)).sub
    (((((p2).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.label 24)).right q10)).sub
    (((((((((((p2).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q11)).sub
    (((((((p0).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right h.z.le).right (h.label 30)).right q12)).sub
    (((((((p2).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.label 28)).right q13)).sub
    (((((((((p2).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right h.z.le).right (h.label 30)).right q14)).sub
    ((((((((p2).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right q15))
  unfold blockc01
  ring

#print axioms Direct.boundblockc01

theorem Direct.boundblockc02 (h : Direct v e x) :
    Minor v e (v x.z) (blockc02 x) := by
  have p0 := factor h.left h.d h.toCommon.unit
  have p1 := factor h.left h.d h.d
  have p2 := factor h.left h.toCommon.unit h.toCommon.unit
  have p3 := triple h.a h.d
  have q0 : v (75/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 75 8 (by decide) (by decide)
  have q1 : v (100:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 100 (by decide)).le
  have q2 : v (2:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have q3 : v (271/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 271 32 (by decide) (by decide)
  have q4 : v (9/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 9 4 (by decide) (by decide)
  have q5 : v (45:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 45 (by decide)).le
  have q6 : v (70:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 70 (by decide)).le
  have q7 : v (5/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 8 (by decide) (by decide)
  have q8 : v (4/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 4 3 (by decide) (by decide)
  have q9 : v (6:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 6 (by decide)).le
  have q10 : v (1145/1024:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 1145 1024 (by decide) (by decide)
  have q11 : v (16:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 16 (by decide)).le
  have q12 : v (225/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 225 16 (by decide) (by decide)
  have q13 : v (40:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 40 (by decide)).le
  have q14 : v (25/96:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 25 96 (by decide) (by decide)
  apply put ((((((((((((((((((((((((p0).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right q0).add
    ((((p1).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right q1)).add
    (((((p2).right (h.left.trans h.z).le).right (h.f.trans h.z).le).right (h.label 28)).right q2)).add
    (((((((p2).right (h.left.trans h.z).le).right (h.f.trans h.z).le).right (h.left.trans h.z).le).right h.z.le).right (h.label 30)).right q2)).add
    (((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 28)).right q3)).add
    ((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 26)).right q4)).add
    (((p1).right (h.label 28)).right q5)).sub
    (((((p0).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right (h.label 28)).right q6)).sub
    ((((((((p2).right (h.left.trans h.z).le).right (h.f.trans h.z).le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right q7)).sub
    ((((((p2).right (h.left.trans h.z).le).right (h.f.trans h.z).le).right (h.left.trans h.z).le).right (h.left.trans h.z).le).right q8)).sub
    ((((p0).right (h.left.trans h.z).le).right (h.f.trans h.z).le).right q9)).sub
    ((((((((((p0).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q10)).sub
    ((((p0).right (h.label 28)).right (h.label 28)).right q11)).sub
    (((p0).right (h.label 24)).right q2)).sub
    ((((((p1).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right q12)).sub
    ((p3).right q13)).sub
    (((((((((p2).right (h.f.trans h.z).le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q14))
  unfold blockc02
  ring

#print axioms Direct.boundblockc02

theorem Direct.boundblockc03 (h : Direct v e x) :
    Minor v e (v x.z) (blockc03 x) := by
  have p0 := factor h.left h.toCommon.unit h.toCommon.unit
  have p1 := factor h.f h.toCommon.unit h.toCommon.unit
  have p2 := factor h.f h.d h.toCommon.unit
  have p3 := factor h.f h.d h.d
  have p4 := factor h.square h.toCommon.unit h.toCommon.unit
  have p5 := spare (le_refl (v x.z)) h.nz h.small h.toCommon.unit
  have p6 := factor h.left h.d h.toCommon.unit
  have q0 : v (5/6:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 6 (by decide) (by decide)
  have q1 : v (125/1024:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 125 1024 (by decide) (by decide)
  have q2 : v (5/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 12 (by decide) (by decide)
  have q3 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 2 3 (by decide) (by decide)
  have q4 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 21 32 (by decide) (by decide)
  have q5 : v (2:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have q6 : v (5/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 8 (by decide) (by decide)
  have q7 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 2 (by decide) (by decide)
  have q8 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 3 (by decide) (by decide)
  have q9 : v (61/96:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 61 96 (by decide) (by decide)
  have q10 : v (1/8:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 8 (by decide) (by decide)
  apply put ((((((((((((((((((((((p0).right (h.f.trans h.z).le).right h.z.le).right (h.label 30)).right (h.label 28)).right q0).add
    ((((((((((p1).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q1)).add
    ((((((p1).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 26)).right q2)).add
    ((((p1).right (h.label 28)).right (h.label 28)).right q3)).add
    ((((((p2).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right q4)).add
    ((p3).right q5)).add
    ((((((p4).right h.z.le).right (h.label 22)).right (h.label 30)).right (h.label 30)).right q6)).add
    ((p5).right (h.label 18))).sub
    (((((p0).right (h.f.trans h.z).le).right h.z.le).right (h.label 26)).right q3)).sub
    (((((p6).right (h.f.trans h.z).le).right h.z.le).right (h.label 30)).right q7)).sub
    ((((p0).right (h.f.trans h.z).le).right (h.f.trans h.z).le).right q8)).sub
    (((((((p1).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 28)).right q9)).sub
    (((p1).right (h.label 24)).right q3)).sub
    (((p2).right (h.label 28)).right q5)).sub
    (((((p1).right (h.f.trans h.z).le).right h.z.le).right (h.label 30)).right q10)).sub
    (((p5).right (h.label 22)).right (h.label 28))).sub
    ((((p5).right (h.label 20)).right (h.label 30)).right q6))
  unfold blockc03
  ring

#print axioms Direct.boundblockc03

theorem Direct.boundblockc04 (h : Direct v e x) :
    Minor v e (v x.z) (blockc04 x) := by
  have p0 := factor h.square h.toCommon.unit h.toCommon.unit
  have p1 := spare (le_refl (v x.z)) h.nz h.small h.toCommon.unit
  have p2 := spare (le_refl (v x.z)) h.nz h.small h.d
  have p3 := factor h.square h.d h.toCommon.unit
  have p4 := factor h.square h.d h.d
  have q0 : v (64375/1048576:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 64375 1048576 (by decide) (by decide)
  have q1 : v (2965/6144:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 2965 6144 (by decide) (by decide)
  have q2 : v (525/512:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 525 512 (by decide) (by decide)
  have q3 : v (4/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 4 3 (by decide) (by decide)
  have q4 : v (13/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 13 24 (by decide) (by decide)
  have q5 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 2 3 (by decide) (by decide)
  have q6 : v (399/8192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 399 8192 (by decide) (by decide)
  have q7 : v (27/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 27 64 (by decide) (by decide)
  have q8 : v (45661/98304:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 45661 98304 (by decide) (by decide)
  have q9 : v (835/1536:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 835 1536 (by decide) (by decide)
  have q10 : v (105/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 105 64 (by decide) (by decide)
  have q11 : v (7/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 7 12 (by decide) (by decide)
  have q12 : v (49/256:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 49 256 (by decide) (by decide)
  have q13 : v (3/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 3 4 (by decide) (by decide)
  have q14 : v (35/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 35 128 (by decide) (by decide)
  apply put ((((((((((((((((((((((((((((((p0).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q0).add
    ((((((((((p0).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 26)).right q1)).add
    ((((((((p0).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 28)).right q2)).add
    (((((p1).right (h.label 30)).right (h.label 28)).right (h.label 24)).right q3)).add
    ((((((p0).right h.z.le).right (h.label 30)).right (h.label 26)).right (h.label 26)).right q4)).add
    (((((p1).right (h.label 28)).right (h.label 28)).right (h.label 26)).right q5)).add
    ((p2).right (h.label 22))).add
    ((((((((((p3).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q6)).add
    ((((((p3).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 26)).right q7)).sub
    (((((((((((p0).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right q8)).sub
    (((((((p0).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 24)).right q9)).sub
    (((((((p0).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 26)).right q10)).sub
    ((((((p1).right (h.label 30)).right (h.label 28)).right (h.label 28)).right (h.label 28)).right q11)).sub
    ((((p1).right (h.label 26)).right (h.label 24)).right q5)).sub
    (((((((p3).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right q12)).sub
    ((((p2).right (h.label 30)).right (h.label 24)).right q13)).sub
    ((((((p4).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q14))
  unfold blockc04
  ring

#print axioms Direct.boundblockc04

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

theorem Exchanged.boundblockd00 (h : Exchanged v e x) :
    Minor v e 1 (blockd00 x+x.d^2*(x.y 25-x.y 29*x.y 28*(7/8))) := by
  have p0 := spare (map_one v).le zero_lt_one h.small h.toCommon.unit
  have p1 := factor h.a h.f h.toCommon.unit
  have p2 := spare (map_one v).le zero_lt_one h.small h.d
  have p3 := factor h.a h.toCommon.unit h.toCommon.unit
  have q0 : v (4/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 4 3 (by decide) (by decide)
  have q1 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 2 3 (by decide) (by decide)
  have q2 : v (7/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 7 12 (by decide) (by decide)
  have q3 : v (15/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 15 8 (by decide) (by decide)
  have q4 : v (13/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 13 8 (by decide) (by decide)
  have q5 : v (5/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 8 (by decide) (by decide)
  have q6 : v (3/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 3 4 (by decide) (by decide)
  have q7 : v (2:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  apply put ((((((((((((((((p0).right (h.label 17)).add
    (((((p0).right (h.label 29)).right (h.label 28)).right (h.label 24)).right q0)).add
    (((((p0).right (h.label 28)).right (h.label 28)).right (h.label 25)).right q1)).add
    ((((p1).right (h.label 29)).right (h.label 28)).right q2)).add
    ((p2).right (h.label 21))).add
    ((((((p3).right h.a.le).right (h.label 29)).right (h.label 28)).right (h.label 28)).right q3)).add
    (((((p3).right h.a.le).right (h.label 29)).right (h.label 24)).right q4)).sub
    (((p0).right (h.label 21)).right (h.label 28))).sub
    ((((p0).right (h.label 20)).right (h.label 29)).right q5)).sub
    ((((((p0).right (h.label 29)).right (h.label 28)).right (h.label 28)).right (h.label 28)).right q2)).sub
    ((((p0).right (h.label 25)).right (h.label 24)).right q1)).sub
    (((p1).right (h.label 25)).right q1)).sub
    ((((p2).right (h.label 29)).right (h.label 24)).right q6)).sub
    ((((p3).right h.a.le).right (h.label 21)).right q7)).sub
    ((((p3).right h.a.le).right (h.label 28)).right (h.label 25)))
  unfold blockd00
  ring

#print axioms Exchanged.boundblockd00

theorem Exchanged.boundblockd01 (h : Exchanged v e x) :
    Minor v e 1 (blockd01 x) := by
  have p0 := factor h.a h.toCommon.unit h.toCommon.unit
  have p1 := factor h.a h.f h.toCommon.unit
  have p2 := factor h.a h.d h.toCommon.unit
  have p3 := factor h.a h.d h.d
  have q0 : v (167/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 167 24 (by decide) (by decide)
  have q1 : v (4/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 4 3 (by decide) (by decide)
  have q2 : v (1/4:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 4 (by decide) (by decide)
  have q3 : v (5/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 5 3 (by decide) (by decide)
  have q4 : v (7:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 7 (by decide)).le
  have q5 : v (15/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 15 2 (by decide) (by decide)
  have q6 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 2 (by decide) (by decide)
  have q7 : v (35301/65536:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 35301 65536 (by decide) (by decide)
  have q8 : v (73/96:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 73 96 (by decide) (by decide)
  have q9 : v (593/384:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 593 384 (by decide) (by decide)
  have q10 : v (191/96:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 191 96 (by decide) (by decide)
  have q11 : v (45/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 45 2 (by decide) (by decide)
  have q12 : v (47/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 47 4 (by decide) (by decide)
  have q13 : v (7219/12288:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 7219 12288 (by decide) (by decide)
  have q14 : v (7595/3072:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 7595 3072 (by decide) (by decide)
  apply put (((((((((((((((((((((((p0).right h.a.le).right h.a.le).right h.a.le).right (h.label 29)).right (h.label 28)).right q0).add
    ((((((p0).right h.a.le).right h.a.le).right h.a.le).right (h.label 25)).right q1)).add
    ((((((((p0).right h.a.le).right h.a.le).right h.a.le).right h.a.le).right h.a.le).right (h.label 29)).right q2)).add
    (((((p1).right h.a.le).right h.a.le).right (h.label 29)).right q3)).add
    ((((p2).right h.a.le).right (h.label 25)).right q4)).add
    ((((p3).right h.a.le).right (h.label 29)).right q5)).add
    (((((p0).right h.z.le).right (h.label 22)).right (h.label 29)).right q6)).add
    (((((p0).right h.z.le).right (h.label 21)).right (h.label 30)).right q6)).add
    (((((((((((((p0).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right q7)).add
    (((((((((p0).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right q8)).add
    (((((((((p0).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right q9)).add
    (((((((((p0).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right q10)).sub
    ((((((p2).right h.a.le).right h.a.le).right h.a.le).right (h.label 29)).right q11)).sub
    (((((p2).right h.a.le).right (h.label 29)).right (h.label 28)).right q12)).sub
    (((p0).right h.z.le).right (h.label 19))).sub
    ((((((((((((p0).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right q13)).sub
    ((((((((((p0).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right q14))
  unfold blockd01
  ring

#print axioms Exchanged.boundblockd01

theorem Exchanged.boundblockd02 (h : Exchanged v e x) :
    Minor v e 1 (blockd02 x) := by
  have p0 := factor h.a h.toCommon.unit h.toCommon.unit
  have q0 : v (77/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 77 32 (by decide) (by decide)
  have q1 : v (2:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have q2 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 2 3 (by decide) (by decide)
  have q3 : v (631/768:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 631 768 (by decide) (by decide)
  have q4 : v (493/768:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 493 768 (by decide) (by decide)
  have q5 : v (1/12:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 12 (by decide) (by decide)
  have q6 : v (21/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 21 8 (by decide) (by decide)
  have q7 : v (57/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 57 64 (by decide) (by decide)
  have q8 : v (83/96:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 83 96 (by decide) (by decide)
  have q9 : v (25/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 25 12 (by decide) (by decide)
  have q10 : v (35219/49152:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 35219 49152 (by decide) (by decide)
  have q11 : v (11/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 11 8 (by decide) (by decide)
  have q12 : v (167/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 167 48 (by decide) (by decide)
  apply put (((((((((((((((((((((((p0).right h.z.le).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right q0).add
    (((((p0).right h.z.le).right (h.label 28)).right (h.label 23)).right q1)).add
    (((((p0).right h.z.le).right (h.label 27)).right (h.label 24)).right q2)).add
    (((((p0).right h.z.le).right (h.label 26)).right (h.label 25)).right q2)).add
    (((((((((((p0).right h.z.le).right h.a.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right q3)).add
    (((((((((p0).right h.z.le).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right q4)).add
    ((((((((p0).right h.z.le).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 28)).right (h.label 27)).right q5)).add
    (((((((p0).right h.z.le).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 23)).right q6)).sub
    ((((((((p0).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 23)).right q7)).sub
    ((((((p0).right h.z.le).right (h.label 30)).right (h.label 29)).right (h.label 24)).right q8)).sub
    ((((((p0).right h.z.le).right (h.label 30)).right (h.label 28)).right (h.label 25)).right q9)).sub
    (((((((p0).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 27)).right (h.label 26))).sub
    ((((((p0).right h.z.le).right (h.label 29)).right (h.label 28)).right (h.label 26)).right q9)).sub
    ((((((p0).right h.z.le).right (h.label 28)).right (h.label 28)).right (h.label 27)).right q2)).sub
    ((((((((((((p0).right h.z.le).right h.a.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right q10)).sub
    ((((((((p0).right h.z.le).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 25)).right q11)).sub
    ((((((((p0).right h.z.le).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 29)).right (h.label 26)).right q12))
  unfold blockd02
  ring

#print axioms Exchanged.boundblockd02

theorem Exchanged.boundblockd03 (h : Exchanged v e x) :
    Minor v e 1 (blockd03 x) := by
  have p0 := factor h.a h.toCommon.unit h.toCommon.unit
  have p1 := factor h.a h.d h.toCommon.unit
  have p2 := factor h.a h.f h.toCommon.unit
  have q0 : v (4/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 4 3 (by decide) (by decide)
  have q1 : v (669/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 669 64 (by decide) (by decide)
  have q2 : v (39/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 39 32 (by decide) (by decide)
  have q3 : v (29/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 29 48 (by decide) (by decide)
  have q4 : v (10/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 10 3 (by decide) (by decide)
  have q5 : v (47/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 47 24 (by decide) (by decide)
  have q6 : v (431/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 431 48 (by decide) (by decide)
  have q7 : v (53/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 53 12 (by decide) (by decide)
  have q8 : v (19/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 19 2 (by decide) (by decide)
  have q9 : v (2663/1536:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 2663 1536 (by decide) (by decide)
  have q10 : v (2:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have q11 : v (1/6:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 6 (by decide) (by decide)
  have q12 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 3 (by decide) (by decide)
  have q13 : v (945/256:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 945 256 (by decide) (by decide)
  have q14 : v (7/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 7 3 (by decide) (by decide)
  have q15 : v (28/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 28 3 (by decide) (by decide)
  have q16 : v (7/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 7 8 (by decide) (by decide)
  apply put (((((((((((((((((((((((p0).right h.z.le).right h.a.le).right h.z.le).right (h.label 27)).right (h.label 26)).right q0).add
    ((((((((p1).right h.z.le).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 29)).right q1)).add
    ((((((((((p0).right h.z.le).right h.a.le).right h.a.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 27)).right q2)).add
    ((((((((p0).right h.z.le).right h.a.le).right h.a.le).right (h.label 30)).right (h.label 29)).right (h.label 28)).right q3)).add
    (((((((p0).right h.z.le).right h.a.le).right h.a.le).right (h.label 28)).right (h.label 27)).right q4)).add
    (((((((((p0).right h.z.le).right h.a.le).right h.a.le).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 27)).right q5)).add
    (((((((((p0).right h.z.le).right h.a.le).right h.a.le).right h.a.le).right h.a.le).right (h.label 30)).right (h.label 29)).right q6)).add
    (((((((p1).right h.z.le).right h.a.le).right h.a.le).right (h.label 30)).right (h.label 29)).right q7)).sub
    (((((((p1).right h.z.le).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 27)).right q8)).sub
    (((((((((((p0).right h.z.le).right h.a.le).right h.a.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right q9)).sub
    (((((((p0).right h.z.le).right h.a.le).right h.a.le).right (h.label 30)).right (h.label 25)).right q10)).sub
    (((((((p0).right h.z.le).right h.a.le).right h.a.le).right (h.label 29)).right (h.label 26)).right q11)).sub
    ((((((p0).right h.z.le).right h.a.le).right h.a.le).right (h.label 23)).right q12)).sub
    ((((((((((p0).right h.z.le).right h.a.le).right h.a.le).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 29)).right q13)).sub
    ((((((((p0).right h.z.le).right h.a.le).right h.a.le).right h.a.le).right h.a.le).right (h.label 27)).right q14)).sub
    ((((((p1).right h.z.le).right h.a.le).right h.a.le).right (h.label 27)).right q15)).sub
    ((((((p2).right h.z.le).right h.a.le).right (h.label 30)).right (h.label 29)).right q16))
  unfold blockd03
  ring

#print axioms Exchanged.boundblockd03

theorem Exchanged.boundblockd04 (h : Exchanged v e x) :
    Minor v e 1 (blockd04 x) := by
  have p0 := factor h.a h.f h.toCommon.unit
  have p1 := factor h.a h.d h.toCommon.unit
  have p2 := factor h.a h.d h.d
  have p3 := factor (h.b.trans h.small) h.toCommon.unit h.toCommon.unit
  have q0 : v (315/256:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 315 256 (by decide) (by decide)
  have q1 : v (13/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 13 4 (by decide) (by decide)
  have q2 : v (7:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 7 (by decide)).le
  have q3 : v (3/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 3 4 (by decide) (by decide)
  have q4 : v (9517/12288:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 9517 12288 (by decide) (by decide)
  have q5 : v (19/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 19 16 (by decide) (by decide)
  have q6 : v (21/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 21 16 (by decide) (by decide)
  have q7 : v (2:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have q8 : v (4:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 4 (by decide)).le
  have q9 : v (49/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 49 8 (by decide) (by decide)
  have q10 : v (133/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 133 192 (by decide) (by decide)
  have q11 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 2 (by decide) (by decide)
  have q12 : v (36299/393216:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 36299 393216 (by decide) (by decide)
  have q13 : v (103/384:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 103 384 (by decide) (by decide)
  apply put ((((((((((((((((((((p0).right h.z.le).right h.a.le).right (h.label 27)).add
    (((((((((p1).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right q0)).add
    (((((p1).right h.z.le).right (h.label 30)).right (h.label 25)).right q1)).add
    (((((p1).right h.z.le).right (h.label 29)).right (h.label 26)).right q1)).add
    ((((p2).right h.z.le).right (h.label 27)).right q2)).add
    ((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 27)).right q3)).add
    ((p3).right (h.label 20))).add
    (((((((((((p3).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right q4)).sub
    ((((((((p1).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 27)).right q5)).sub
    ((((((p1).right h.z.le).right (h.label 30)).right (h.label 29)).right (h.label 28)).right q6)).sub
    (((((p1).right h.z.le).right (h.label 28)).right (h.label 27)).right q7)).sub
    ((((p1).right h.z.le).right (h.label 23)).right q8)).sub
    (((((p2).right h.z.le).right (h.label 30)).right (h.label 29)).right q9)).sub
    (((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 29)).right q10)).sub
    ((((((p3).right h.z.le).right h.z.le).right (h.label 22)).right (h.label 30)).right q11)).sub
    ((((((((((((((p3).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q12)).sub
    ((((((((((p3).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 26)).right q13))
  unfold blockd04
  ring

#print axioms Exchanged.boundblockd04

theorem Exchanged.boundblockd05 (h : Exchanged v e x) :
    Minor v e 1 (blockd05 x) := by
  have p0 := factor (h.b.trans h.small) h.toCommon.unit h.toCommon.unit
  have p1 := factor (h.b.trans h.small) h.d h.toCommon.unit
  have p2 := factor (h.b.trans h.small) h.d h.d
  have q0 : v (15/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 15 64 (by decide) (by decide)
  have q1 : v (7/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 7 12 (by decide) (by decide)
  have q2 : v (2:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have q3 : v (1299/8192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 1299 8192 (by decide) (by decide)
  have q4 : v (15/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 15 4 (by decide) (by decide)
  have q5 : v (13/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 13 4 (by decide) (by decide)
  have q6 : v (235/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 235 32 (by decide) (by decide)
  have q7 : v (14:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 14 (by decide)).le
  have q8 : v (15:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 15 (by decide)).le
  have q9 : v (16105/2048:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 16105 2048 (by decide) (by decide)
  have q10 : v (409/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 409 192 (by decide) (by decide)
  have q11 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.toCommon.rat 1 3 (by decide) (by decide)
  have q12 : v (4:K)≤1 := by simpa only [Nat.cast_ofNat] using (h.scalar 4 (by decide)).le
  have q13 : v (195/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 195 128 (by decide) (by decide)
  have q14 : v (19/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 19 16 (by decide) (by decide)
  have q15 : v (47/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.toCommon.rat 47 2 (by decide) (by decide)
  apply put (((((((((((((((((((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 24)).right q0).add
    (((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 28)).right (h.label 26)).right q1)).add
    (((((p0).right (h.label 28)).right (h.label 28)).right (h.label 28)).right q2)).add
    (((((((((((((p0).right h.a.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q3)).add
    (((((((p0).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 28)).right (h.label 28)).right q4)).add
    ((((((p0).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 24)).right q5)).add
    (((((((((p1).right h.a.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q6)).add
    (((((p1).right h.a.le).right h.z.le).right (h.label 26)).right q7)).add
    (((((p2).right h.a.le).right h.z.le).right (h.label 30)).right q8)).add
    ((((((((((((p0).right h.a.le).right h.a.le).right h.z.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right q9)).sub
    ((((((((p0).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 28)).right q10)).sub
    ((((((p0).right h.z.le).right h.z.le).right (h.label 26)).right (h.label 26)).right q11)).sub
    (((((p0).right h.a.le).right h.z.le).right (h.label 22)).right q12)).sub
    ((((((((((p0).right h.a.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right q13)).sub
    (((((((((p0).right h.a.le).right h.z.le).right h.z.le).right h.z.le).right (h.label 30)).right (h.label 30)).right (h.label 26)).right q14)).sub
    ((((((p0).right h.a.le).right h.z.le).right (h.label 28)).right (h.label 26)).right q2)).sub
    ((((((p1).right h.a.le).right h.z.le).right (h.label 30)).right (h.label 28)).right q15))
  unfold blockd05
  ring

#print axioms Exchanged.boundblockd05

end Force
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
