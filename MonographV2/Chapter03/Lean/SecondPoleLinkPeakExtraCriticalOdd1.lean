import SecondPoleLinkPeakExtraInputs
import SecondPoleLinkPeakExtraIdentity

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 19000
variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [CommRing R]
open Front Upper

structure Narrow (v : Valuation K Γ) (M A F : Γ) (x : Raw K) : Prop where
  m : M<1
  a : A<1
  p : 0<M
  f : 1<F
  af : A=M*F
  raw : v x.f=F
  alpha : v x.a≤A
  beta : v x.b≤M
  rate : v x.z=A*M
  ordinary : v x.d<F
  g : v x.g≤1
  e : v x.e≤A
  y : ∀ j, v (x.y j)≤1
  nat : ∀ n : ℕ, n≠0 → v (n:K)=1

def Tiny (v : Valuation K Γ) (Z : Γ) (x : K) := v x<Z

variable {v : Valuation K Γ} {M A F : Γ} {x : Raw K}
namespace Tiny
variable {Z : Γ} {a b : K}

theorem right (ha : Tiny v Z a) (hb : v b≤1) : Tiny v Z (a*b) := by
  unfold Tiny
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le hb).trans_lt ha

theorem add (ha : Tiny v Z a) (hb : Tiny v Z b) : Tiny v Z (a+b) :=
  v.map_add_lt ha hb

theorem sub (ha : Tiny v Z a) (hb : Tiny v Z b) : Tiny v Z (a-b) :=
  v.map_sub_lt ha hb

end Tiny

namespace Narrow
variable (h : Narrow v M A F x)
include h

theorem fp : 0<F := zero_lt_one.trans h.f
theorem ap : 0<A := by rw [h.af];exact mul_pos h.p h.fp
theorem small_a : v x.a≤1 := h.alpha.trans h.a.le
theorem small_b : v x.b≤1 := h.beta.trans h.m.le
theorem small_e : v x.e≤1 := h.e.trans h.a.le
theorem small_z : v x.z≤1 := h.rate.trans_le ((mul_le_of_le_one_right zero_le h.m.le).trans h.a.le)
theorem rational (n m : ℕ) (hn : n≠0) (hm : m≠0) : v ((n:K)/(m:K))≤1 := by
  rw [map_div₀,h.nat _ hn,h.nat _ hm,div_one]

theorem beta_d : v (x.b*x.d)≤1 := by
  rw [map_mul]
  exact (mul_le_mul h.beta h.ordinary.le zero_le zero_le).trans (h.af.symm.trans_le h.a.le)

theorem z_d : v (x.z*x.d)≤A := by
  rw [map_mul,h.rate,mul_assoc]
  apply mul_le_of_le_one_right zero_le
  exact (mul_le_mul_of_nonneg_left h.ordinary.le zero_le).trans (h.af.symm.trans_le h.a.le)

theorem seeds :
    Tiny v (A*F) x.a ∧ Tiny v (A*F) (x.a*x.d) ∧ Tiny v (A*F) (x.a*x.b*x.d*x.d) ∧
    Tiny v (A*F) x.z ∧ Tiny v (A*F) (x.z*x.d) ∧ Tiny v (A*F) (x.z*x.d*x.d) ∧
    Tiny v F 1 ∧ Tiny v F x.d ∧ Tiny v F (x.b*x.d*x.d) ∧
    Tiny v F (x.z*x.d*x.d) ∧ Tiny v F (x.b*x.f) ∧ Tiny v F (x.z*x.f) := by
  have p := lt_mul_of_one_lt_right h.ap h.f
  have q : v x.z≤A := h.rate.trans_le (mul_le_of_le_one_right zero_le h.m.le)
  refine ⟨h.alpha.trans_lt p,?_,?_,q.trans_lt p,h.z_d.trans_lt p,?_,?_,h.ordinary,?_,?_,?_,?_⟩
  · unfold Tiny
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right h.alpha zero_le).trans_lt (mul_lt_mul_of_pos_left h.ordinary h.ap)
  · unfold Tiny
    rw [mul_assoc x.a x.b x.d,map_mul,map_mul v x.a]
    have e := (mul_le_of_le_one_right zero_le h.beta_d).trans h.alpha
    exact (mul_le_mul_of_nonneg_right e zero_le).trans_lt (mul_lt_mul_of_pos_left h.ordinary h.ap)
  · unfold Tiny
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right h.z_d zero_le).trans_lt (mul_lt_mul_of_pos_left h.ordinary h.ap)
  · unfold Tiny
    rw [map_one]
    exact h.f
  · unfold Tiny
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le h.beta_d).trans_lt h.ordinary
  · unfold Tiny
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (h.z_d.trans h.a.le)).trans_lt h.ordinary
  · unfold Tiny
    rw [map_mul,h.raw]
    exact mul_lt_of_lt_one_left h.fp (h.beta.trans_lt h.m)
  unfold Tiny
  rw [map_mul,h.raw]
  exact mul_lt_of_lt_one_left h.fp (q.trans_lt h.a)

#print axioms fp
#print axioms ap
#print axioms small_a
#print axioms small_b
#print axioms small_z
#print axioms small_e
#print axioms rational
#print axioms beta_d
#print axioms z_d
#print axioms seeds
end Narrow
#print axioms Narrow
#print axioms Tiny
#print axioms Tiny.add
#print axioms Tiny.sub
#print axioms Tiny.right
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 23000
open Upper
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {M A F : Γ} {x : Raw K}

def lower0 (x : Raw K) :=
  x.z*x.y 22*x.b
    +x.a*x.y 21
    +x.z*x.y 19
    +x.z*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.b*x.z*x.z*x.z*x.z*(399/8192)
    +x.a*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*(11081/24576)
    +x.z*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*(2965/6144)
    +x.z*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*(4053/2048)
    +x.a*x.y 30*x.y 30*x.y 30*x.y 29*x.a*x.z*x.z*x.z*(175/512)
    +x.a*x.y 30*x.y 30*x.y 30*x.a*x.b*x.z*x.z*x.z*(615/64)
    -x.z*x.y 22*x.y 29*(5/8)
    -x.z*x.y 21*x.y 30*(5/8)
    -x.z*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*(87731/196608)
    -x.a*x.y 30*x.y 30*x.y 30*x.y 30*x.b*x.z*x.z*x.z*x.z*(1145/1024)
    -x.z*x.d*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(203/512)
    -x.z*x.y 30*x.y 30*x.y 30*x.y 28*x.b*x.z*x.z*(49/256)
    -x.a*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*(23/48)
    -x.z*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*(835/1536)

theorem Narrow.lower0 (h : Narrow v M A F x) : Tiny v (A*F) (lower0 x) := by
  obtain ⟨s0,_,_,s3,s4,_,_,_,_,_,_,_⟩ := h.seeds
  have n0 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have n1 : v (87731/196608:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 87731 196608 (by decide) (by decide)
  have n2 : v (399/8192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 399 8192 (by decide) (by decide)
  have n3 : v (11081/24576:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11081 24576 (by decide) (by decide)
  have n4 : v (2965/6144:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2965 6144 (by decide) (by decide)
  have n5 : v (1145/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1145 1024 (by decide) (by decide)
  have n6 : v (4053/2048:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4053 2048 (by decide) (by decide)
  have n7 : v (175/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 175 512 (by decide) (by decide)
  have n8 : v (203/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 203 512 (by decide) (by decide)
  have n9 : v (49/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 256 (by decide) (by decide)
  have n10 : v (23/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 48 (by decide) (by decide)
  have n11 : v (835/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 835 1536 (by decide) (by decide)
  have n12 : v (615/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 615 64 (by decide) (by decide)
  exact ((((((((((((((((((s3).right (h.y 22)).right h.small_b).add
    ((s0).right (h.y 21))).add
    ((s3).right (h.y 19))).add
    ((((((((((((s3).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 30)).right h.small_b).right h.small_z).right h.small_z).right h.small_z).right h.small_z).right n2)).add
    (((((((((((s0).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 29)).right h.small_z).right h.small_z).right h.small_z).right h.small_z).right n3)).add
    (((((((((((s3).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 27)).right h.small_z).right h.small_z).right h.small_z).right h.small_z).right n4)).add
    (((((((((s3).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 29)).right (h.y 28)).right h.small_z).right h.small_z).right n6)).add
    ((((((((((s0).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 29)).right h.small_a).right h.small_z).right h.small_z).right h.small_z).right n7)).add
    ((((((((((s0).right (h.y 30)).right (h.y 30)).right (h.y 30)).right h.small_a).right h.small_b).right h.small_z).right h.small_z).right h.small_z).right n12)).sub
    ((((s3).right (h.y 22)).right (h.y 29)).right n0)).sub
    ((((s3).right (h.y 21)).right (h.y 30)).right n0)).sub
    ((((((((((((s3).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 29)).right h.small_z).right h.small_z).right h.small_z).right h.small_z).right n1)).sub
    (((((((((((s0).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 30)).right h.small_b).right h.small_z).right h.small_z).right h.small_z).right h.small_z).right n5)).sub
    ((((((((s4).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 29)).right h.small_z).right h.small_z).right n8)).sub
    (((((((((s3).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 28)).right h.small_b).right h.small_z).right h.small_z).right n9)).sub
    ((((((((((s0).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 27)).right h.small_z).right h.small_z).right h.small_z).right h.small_z).right n10)).sub
    ((((((((s3).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 25)).right h.small_z).right h.small_z).right n11)

#print axioms lower0
#print axioms Narrow.lower0

def lower1 (x : Raw K) :=
  x.a*x.y 30*x.y 30*x.y 29*x.a*x.a*x.z*x.z*(221/192)
    +x.a*x.y 30*x.y 30*x.y 28*x.b*x.z*x.z*(271/32)
    +x.z*x.d*x.y 30*x.y 30*x.y 27*x.z*x.z*(27/64)
    +x.z*x.y 30*x.y 30*x.y 26*x.b*x.z*x.z*(27/64)
    +x.a*x.y 30*x.y 30*x.y 25*x.z*x.z*(39/64)
    +x.z*x.y 30*x.y 30*x.y 23*x.z*x.z*(5/8)
    +x.a*x.y 30*x.y 30*x.a*x.a*x.b*x.z*x.z*(75/8)
    +x.a*x.y 30*x.y 29*x.y 28*x.a*x.z*(7/32)
    +x.z*x.d*x.y 30*x.y 29*x.y 28*(21/32)
    -x.z*x.d*x.y 30*x.y 30*x.y 30*x.b*x.z*x.z*(35/64)
    -x.a*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*(833/768)
    -x.z*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*(759/512)
    -x.a*x.d*x.y 30*x.y 30*x.y 29*x.z*x.z*(133/64)
    -x.z*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*(105/64)
    -x.a*x.y 30*x.y 30*x.y 27*x.a*x.z*x.z*x.z*(5/16)
    -x.a*x.d*x.y 30*x.y 30*x.b*x.z*x.z*(225/8)
    -x.z*x.y 30*x.y 29*x.y 28*x.y 28*(7/4)

theorem Narrow.lower1 (h : Narrow v M A F x) : Tiny v (A*F) (lower1 x) := by
  obtain ⟨s0,s1,_,s3,s4,_,_,_,_,_,_,_⟩ := h.seeds
  have n0 : v (35/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 64 (by decide) (by decide)
  have n1 : v (833/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 833 768 (by decide) (by decide)
  have n2 : v (759/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 759 512 (by decide) (by decide)
  have n3 : v (221/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 221 192 (by decide) (by decide)
  have n4 : v (133/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 133 64 (by decide) (by decide)
  have n5 : v (105/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 105 64 (by decide) (by decide)
  have n6 : v (271/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 271 32 (by decide) (by decide)
  have n7 : v (5/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 16 (by decide) (by decide)
  have n8 : v (27/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 64 (by decide) (by decide)
  have n9 : v (39/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 39 64 (by decide) (by decide)
  have n10 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have n11 : v (75/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 75 8 (by decide) (by decide)
  have n12 : v (225/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 225 8 (by decide) (by decide)
  have n13 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have n14 : v (7/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 32 (by decide) (by decide)
  have n15 : v (21/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  exact ((((((((((((((((((((((((s0).right (h.y 30)).right (h.y 30)).right (h.y 29)).right h.small_a).right h.small_a).right h.small_z).right h.small_z).right n3).add
    ((((((((s0).right (h.y 30)).right (h.y 30)).right (h.y 28)).right h.small_b).right h.small_z).right h.small_z).right n6)).add
    (((((((s4).right (h.y 30)).right (h.y 30)).right (h.y 27)).right h.small_z).right h.small_z).right n8)).add
    ((((((((s3).right (h.y 30)).right (h.y 30)).right (h.y 26)).right h.small_b).right h.small_z).right h.small_z).right n8)).add
    (((((((s0).right (h.y 30)).right (h.y 30)).right (h.y 25)).right h.small_z).right h.small_z).right n9)).add
    (((((((s3).right (h.y 30)).right (h.y 30)).right (h.y 23)).right h.small_z).right h.small_z).right n10)).add
    (((((((((s0).right (h.y 30)).right (h.y 30)).right h.small_a).right h.small_a).right h.small_b).right h.small_z).right h.small_z).right n11)).add
    (((((((s0).right (h.y 30)).right (h.y 29)).right (h.y 28)).right h.small_a).right h.small_z).right n14)).add
    (((((s4).right (h.y 30)).right (h.y 29)).right (h.y 28)).right n15)).sub
    ((((((((s4).right (h.y 30)).right (h.y 30)).right (h.y 30)).right h.small_b).right h.small_z).right h.small_z).right n0)).sub
    ((((((((s0).right (h.y 30)).right (h.y 30)).right (h.y 29)).right (h.y 28)).right h.small_z).right h.small_z).right n1)).sub
    ((((((((s3).right (h.y 30)).right (h.y 30)).right (h.y 29)).right (h.y 26)).right h.small_z).right h.small_z).right n2)).sub
    (((((((s1).right (h.y 30)).right (h.y 30)).right (h.y 29)).right h.small_z).right h.small_z).right n4)).sub
    ((((((((s3).right (h.y 30)).right (h.y 30)).right (h.y 28)).right (h.y 27)).right h.small_z).right h.small_z).right n5)).sub
    (((((((((s0).right (h.y 30)).right (h.y 30)).right (h.y 27)).right h.small_a).right h.small_z).right h.small_z).right h.small_z).right n7)).sub
    (((((((s1).right (h.y 30)).right (h.y 30)).right h.small_b).right h.small_z).right h.small_z).right n12)).sub
    ((((((s3).right (h.y 30)).right (h.y 29)).right (h.y 28)).right (h.y 28)).right n13)

#print axioms lower1
#print axioms Narrow.lower1

def lower2 (x : Raw K) :=
  x.a*x.y 30*x.y 29*x.y 26*x.z*x.z*(137/96)
    +x.z*x.y 30*x.y 29*x.y 24*(101/96)
    +x.z*x.d*x.d*x.y 30*x.y 29*(7/8)
    +x.a*x.y 30*x.y 28*x.y 27*x.z*x.z*(7/12)
    +x.z*x.y 30*x.y 28*x.y 25*(4/3)
    +x.z*x.d*x.y 30*x.y 28*x.b*(7/4)
    +x.z*x.y 30*x.y 27*x.y 26*x.z*x.z*(13/12)
    +x.a*x.d*x.y 30*x.y 27*x.z*x.z*(9/4)
    +x.a*x.y 30*x.y 26*x.b*x.z*x.z*(9/4)
    +x.a*x.y 30*x.y 25*x.a*x.z*(5/8)
    -x.a*x.y 30*x.y 29*x.a*x.a*x.a*x.z*(103/48)
    -x.a*x.d*x.y 30*x.y 29*x.a*x.z*(21/8)
    -x.a*x.y 30*x.y 28*x.a*x.b*x.z*(123/4)
    -x.a*x.y 30*x.y 27*x.a*x.a*x.z*x.z*(2/3)
    -x.z*x.d*x.y 30*x.y 25*(3/4)
    -x.z*x.y 30*x.y 24*x.b*(3/4)
    -x.a*x.y 30*x.y 23*x.z*x.z

theorem Narrow.lower2 (h : Narrow v M A F x) : Tiny v (A*F) (lower2 x) := by
  obtain ⟨s0,s1,_,s3,s4,s5,_,_,_,_,_,_⟩ := h.seeds
  have n0 : v (137/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 137 96 (by decide) (by decide)
  have n1 : v (101/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 101 96 (by decide) (by decide)
  have n2 : v (103/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 103 48 (by decide) (by decide)
  have n3 : v (21/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 8 (by decide) (by decide)
  have n4 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have n5 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have n6 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have n7 : v (123/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 123 4 (by decide) (by decide)
  have n8 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have n9 : v (13/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13 12 (by decide) (by decide)
  have n10 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have n11 : v (9/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 4 (by decide) (by decide)
  have n12 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have n13 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  exact ((((((((((((((((((((((s0).right (h.y 30)).right (h.y 29)).right (h.y 26)).right h.small_z).right h.small_z).right n0).add
    (((((s3).right (h.y 30)).right (h.y 29)).right (h.y 24)).right n1)).add
    ((((s5).right (h.y 30)).right (h.y 29)).right n4)).add
    (((((((s0).right (h.y 30)).right (h.y 28)).right (h.y 27)).right h.small_z).right h.small_z).right n5)).add
    (((((s3).right (h.y 30)).right (h.y 28)).right (h.y 25)).right n6)).add
    (((((s4).right (h.y 30)).right (h.y 28)).right h.small_b).right n8)).add
    (((((((s3).right (h.y 30)).right (h.y 27)).right (h.y 26)).right h.small_z).right h.small_z).right n9)).add
    ((((((s1).right (h.y 30)).right (h.y 27)).right h.small_z).right h.small_z).right n11)).add
    (((((((s0).right (h.y 30)).right (h.y 26)).right h.small_b).right h.small_z).right h.small_z).right n11)).add
    ((((((s0).right (h.y 30)).right (h.y 25)).right h.small_a).right h.small_z).right n12)).sub
    ((((((((s0).right (h.y 30)).right (h.y 29)).right h.small_a).right h.small_a).right h.small_a).right h.small_z).right n2)).sub
    ((((((s1).right (h.y 30)).right (h.y 29)).right h.small_a).right h.small_z).right n3)).sub
    (((((((s0).right (h.y 30)).right (h.y 28)).right h.small_a).right h.small_b).right h.small_z).right n7)).sub
    ((((((((s0).right (h.y 30)).right (h.y 27)).right h.small_a).right h.small_a).right h.small_z).right h.small_z).right n10)).sub
    ((((s4).right (h.y 30)).right (h.y 25)).right n13)).sub
    (((((s3).right (h.y 30)).right (h.y 24)).right h.small_b).right n13)).sub
    (((((s0).right (h.y 30)).right (h.y 23)).right h.small_z).right h.small_z)

#print axioms lower2
#print axioms Narrow.lower2

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 23000
open Upper
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {M A F : Γ} {x : Raw K}

def lower3 (x : Raw K) :=
  x.a*x.d*x.y 30*x.a*x.b*x.z*(75)
    +x.z*x.y 29*x.y 28*x.y 26*(4/3)
    +x.a*x.d*x.y 29*x.y 28*(7/4)
    +x.a*x.y 29*x.y 26*x.a*x.z*(1/8)
    +x.a*x.d*x.y 29*x.a*x.a*(5)
    +x.z*x.y 28*x.y 28*x.y 27*(2/3)
    +x.a*x.d*x.y 28*x.b*(90)
    -x.a*x.y 30*x.a*x.a*x.a*x.b*x.z*(125/2)
    -x.a*x.y 29*x.y 28*x.a*x.a*(19/12)
    -x.z*x.d*x.y 29*x.y 26*(3/4)
    -x.a*x.y 29*x.y 24*(3/4)
    -x.a*x.y 29*x.a*x.a*x.a*x.a*(1/2)
    -x.a*x.y 28*x.y 28*x.b*(16)
    -x.a*x.y 28*x.y 27*x.a*x.z
    -x.z*x.y 28*x.y 23
    -x.a*x.y 28*x.a*x.a*x.b*(70)
    -x.a*x.y 27*x.y 26*x.z*x.z*(2/3)

theorem Narrow.lower3 (h : Narrow v M A F x) : Tiny v (A*F) (lower3 x) := by
  obtain ⟨s0,s1,_,s3,s4,_,_,_,_,_,_,_⟩ := h.seeds
  have n0 : v (125/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 125 2 (by decide) (by decide)
  have n1 : v (75:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 75 (by decide)).le
  have n2 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have n3 : v (19/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 12 (by decide) (by decide)
  have n4 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have n5 : v (1/8:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 8 (by decide) (by decide)
  have n6 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have n7 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have n8 : v (5:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 5 (by decide)).le
  have n9 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have n10 : v (16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 16 (by decide)).le
  have n11 : v (70:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 70 (by decide)).le
  have n12 : v (90:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 90 (by decide)).le
  exact (((((((((((((((((((((s1).right (h.y 30)).right h.small_a).right h.small_b).right h.small_z).right n1).add
    (((((s3).right (h.y 29)).right (h.y 28)).right (h.y 26)).right n2)).add
    ((((s1).right (h.y 29)).right (h.y 28)).right n4)).add
    ((((((s0).right (h.y 29)).right (h.y 26)).right h.small_a).right h.small_z).right n5)).add
    (((((s1).right (h.y 29)).right h.small_a).right h.small_a).right n8)).add
    (((((s3).right (h.y 28)).right (h.y 28)).right (h.y 27)).right n9)).add
    ((((s1).right (h.y 28)).right h.small_b).right n12)).sub
    ((((((((s0).right (h.y 30)).right h.small_a).right h.small_a).right h.small_a).right h.small_b).right h.small_z).right n0)).sub
    ((((((s0).right (h.y 29)).right (h.y 28)).right h.small_a).right h.small_a).right n3)).sub
    ((((s4).right (h.y 29)).right (h.y 26)).right n6)).sub
    ((((s0).right (h.y 29)).right (h.y 24)).right n6)).sub
    (((((((s0).right (h.y 29)).right h.small_a).right h.small_a).right h.small_a).right h.small_a).right n7)).sub
    (((((s0).right (h.y 28)).right (h.y 28)).right h.small_b).right n10)).sub
    (((((s0).right (h.y 28)).right (h.y 27)).right h.small_a).right h.small_z)).sub
    (((s3).right (h.y 28)).right (h.y 23))).sub
    ((((((s0).right (h.y 28)).right h.small_a).right h.small_a).right h.small_b).right n11)).sub
    ((((((s0).right (h.y 27)).right (h.y 26)).right h.small_z).right h.small_z).right n9)

#print axioms lower3
#print axioms Narrow.lower3

def lower4 (x : Raw K) :=
  x.a*x.y 27*x.a*x.a*x.a*x.z*(2/3)
    +x.a*x.d*x.y 27*x.a*x.z*(3)
    +x.a*x.y 26*x.a*x.b*x.z*(3)
    +x.z*x.d*x.y 23
    +x.a*x.a*x.a*x.a*x.a*x.b*(12)
    +x.a*x.d*x.a*x.a*x.b*(200)
    -x.z*x.y 27*x.y 24*(2/3)
    -x.z*x.d*x.d*x.y 27
    -x.z*x.y 26*x.y 25*(2/3)
    -x.z*x.d*x.y 26*x.b*(2)
    -x.a*x.y 25*x.a*x.a*(1/3)
    -x.a*x.d*x.y 25*(2)
    -x.a*x.y 24*x.b*(2)
    -x.a*x.b*x.d*x.d*(120)

theorem Narrow.lower4 (h : Narrow v M A F x) : Tiny v (A*F) (lower4 x) := by
  obtain ⟨s0,s1,s2,s3,s4,s5,_,_,_,_,_,_⟩ := h.seeds
  have n0 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have n1 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 3 (by decide)).le
  have n2 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 2 (by decide)).le
  have n3 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have n4 : v (12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 12 (by decide)).le
  have n5 : v (200:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 200 (by decide)).le
  have n6 : v (120:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 120 (by decide)).le
  exact (((((((((((((((((((s0).right (h.y 27)).right h.small_a).right h.small_a).right h.small_a).right h.small_z).right n0).add
    (((((s1).right (h.y 27)).right h.small_a).right h.small_z).right n1)).add
    ((((((s0).right (h.y 26)).right h.small_a).right h.small_b).right h.small_z).right n1)).add
    ((s4).right (h.y 23))).add
    (((((((s0).right h.small_a).right h.small_a).right h.small_a).right h.small_a).right h.small_b).right n4)).add
    (((((s1).right h.small_a).right h.small_a).right h.small_b).right n5)).sub
    ((((s3).right (h.y 27)).right (h.y 24)).right n0)).sub
    ((s5).right (h.y 27))).sub
    ((((s3).right (h.y 26)).right (h.y 25)).right n0)).sub
    ((((s4).right (h.y 26)).right h.small_b).right n2)).sub
    (((((s0).right (h.y 25)).right h.small_a).right h.small_a).right n3)).sub
    (((s1).right (h.y 25)).right n2)).sub
    ((((s0).right (h.y 24)).right h.small_b).right n2)).sub
    ((s2).right n6)

#print axioms lower4
#print axioms Narrow.lower4

theorem Narrow.mixed [CharZero K] (h : Narrow v M A F x) :
    Tiny v (A*F) (Window.Source.reduced ⟨x.a,x.b,x.d,x.z,x.y⟩) := by
  have z : Window.Source.reduced ⟨x.a,x.b,x.d,x.z,x.y⟩=Critical.lower0 x+Critical.lower1 x+Critical.lower2 x+Critical.lower3 x+Critical.lower4 x := by
    unfold Window.Source.reduced
    unfold Critical.lower0 Critical.lower1 Critical.lower2 Critical.lower3 Critical.lower4
    ring
  rw [z]
  exact ((((h.lower0).add h.lower1).add h.lower2).add h.lower3).add h.lower4

#print axioms Narrow.mixed

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 23000
open Upper
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {M A F : Γ} {x : Raw K}

def linear0 (x : Raw K) :=
  1*x.y 21*(1/2)
    +1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*(6209/49152)
    +1*x.y 30*x.y 30*x.y 30*x.y 29*x.a*x.z*x.z*x.z*(315/512)
    +1*x.y 30*x.y 30*x.y 30*x.a*x.b*x.z*x.z*x.z*(235/64)
    +1*x.y 30*x.y 30*x.y 29*x.a*x.a*x.z*x.z*(669/128)
    +1*x.y 30*x.y 30*x.y 28*x.b*x.z*x.z*(299/64)
    +1*x.y 30*x.y 30*x.y 25*x.z*x.z*(15/128)
    +1*x.y 30*x.y 30*x.a*x.a*x.b*x.z*x.z*(1425/16)
    +1*x.y 30*x.y 30*x.g*x.z*x.z*(41/64)
    +1*x.y 30*x.y 29*x.y 26*x.z*x.z*(101/192)
    -1*x.y 30*x.y 30*x.y 30*x.y 30*x.b*x.z*x.z*x.z*x.z*(1425/2048)
    -1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*(103/768)
    -1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*(581/1536)
    -x.d*x.y 30*x.y 30*x.y 29*x.z*x.z*(77/128)
    -1*x.y 30*x.y 30*x.y 27*x.a*x.z*x.z*x.z*(19/32)
    -x.d*x.y 30*x.y 30*x.b*x.z*x.z*(225/16)
    -1*x.y 30*x.y 29*x.y 28*x.a*x.z*(21/32)

theorem Narrow.linear0 (h : Narrow v M A F x) : Tiny v F (linear0 x) := by
  obtain ⟨_,_,_,_,_,_,s6,s7,_,_,_,_⟩ := h.seeds
  have n0 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have n1 : v (6209/49152:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 6209 49152 (by decide) (by decide)
  have n2 : v (1425/2048:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1425 2048 (by decide) (by decide)
  have n3 : v (315/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 315 512 (by decide) (by decide)
  have n4 : v (103/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 103 768 (by decide) (by decide)
  have n5 : v (235/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 235 64 (by decide) (by decide)
  have n6 : v (581/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 581 1536 (by decide) (by decide)
  have n7 : v (669/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 669 128 (by decide) (by decide)
  have n8 : v (77/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 77 128 (by decide) (by decide)
  have n9 : v (299/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 299 64 (by decide) (by decide)
  have n10 : v (19/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 32 (by decide) (by decide)
  have n11 : v (15/128:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 128 (by decide) (by decide)
  have n12 : v (1425/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1425 16 (by decide) (by decide)
  have n13 : v (225/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have n14 : v (41/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 41 64 (by decide) (by decide)
  have n15 : v (21/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have n16 : v (101/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 101 192 (by decide) (by decide)
  exact ((((((((((((((((((s6).right (h.y 21)).right n0).add
    (((((((((((s6).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 29)).right h.small_z).right h.small_z).right h.small_z).right h.small_z).right n1)).add
    ((((((((((s6).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 29)).right h.small_a).right h.small_z).right h.small_z).right h.small_z).right n3)).add
    ((((((((((s6).right (h.y 30)).right (h.y 30)).right (h.y 30)).right h.small_a).right h.small_b).right h.small_z).right h.small_z).right h.small_z).right n5)).add
    (((((((((s6).right (h.y 30)).right (h.y 30)).right (h.y 29)).right h.small_a).right h.small_a).right h.small_z).right h.small_z).right n7)).add
    ((((((((s6).right (h.y 30)).right (h.y 30)).right (h.y 28)).right h.small_b).right h.small_z).right h.small_z).right n9)).add
    (((((((s6).right (h.y 30)).right (h.y 30)).right (h.y 25)).right h.small_z).right h.small_z).right n11)).add
    (((((((((s6).right (h.y 30)).right (h.y 30)).right h.small_a).right h.small_a).right h.small_b).right h.small_z).right h.small_z).right n12)).add
    (((((((s6).right (h.y 30)).right (h.y 30)).right h.g).right h.small_z).right h.small_z).right n14)).add
    (((((((s6).right (h.y 30)).right (h.y 29)).right (h.y 26)).right h.small_z).right h.small_z).right n16)).sub
    (((((((((((s6).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 30)).right h.small_b).right h.small_z).right h.small_z).right h.small_z).right h.small_z).right n2)).sub
    ((((((((((s6).right (h.y 30)).right (h.y 30)).right (h.y 30)).right (h.y 27)).right h.small_z).right h.small_z).right h.small_z).right h.small_z).right n4)).sub
    ((((((((s6).right (h.y 30)).right (h.y 30)).right (h.y 29)).right (h.y 28)).right h.small_z).right h.small_z).right n6)).sub
    (((((((s7).right (h.y 30)).right (h.y 30)).right (h.y 29)).right h.small_z).right h.small_z).right n8)).sub
    (((((((((s6).right (h.y 30)).right (h.y 30)).right (h.y 27)).right h.small_a).right h.small_z).right h.small_z).right h.small_z).right n10)).sub
    (((((((s7).right (h.y 30)).right (h.y 30)).right h.small_b).right h.small_z).right h.small_z).right n13)).sub
    (((((((s6).right (h.y 30)).right (h.y 29)).right (h.y 28)).right h.small_a).right h.small_z).right n15)

#print axioms linear0
#print axioms Narrow.linear0

def linear1 (x : Raw K) :=
  1*x.y 30*x.y 29*x.a*x.a*x.a*x.z*(53/24)
    +x.z*x.f*x.y 30*x.y 29*(7/24)
    +1*x.y 30*x.y 28*x.y 27*x.z*x.z*(7/24)
    +x.d*x.y 30*x.y 27*x.z*x.z*(5/8)
    +1*x.y 30*x.y 26*x.b*x.z*x.z*(5/8)
    +1*x.y 30*x.y 25*x.a*x.z*(13/8)
    +x.d*x.y 30*x.a*x.b*x.z*(15)
    +1*x.y 30*x.e*x.z*(1/16)
    +x.d*x.y 29*x.y 28*(7/8)
    +1*x.y 29*x.y 26*x.a*x.z*(13/8)
    -x.d*x.y 30*x.y 29*x.a*x.z*(49/8)
    -1*x.y 30*x.y 28*x.a*x.b*x.z*(47/4)
    -1*x.y 30*x.y 27*x.a*x.a*x.z*x.z*(19/4)
    -1*x.y 30*x.y 23*x.z*x.z*(1/4)
    -1*x.y 30*x.a*x.a*x.a*x.b*x.z*(225)
    -1*x.y 30*x.a*x.g*x.z*(5/4)
    -1*x.y 29*x.y 28*x.a*x.a*(47/8)

theorem Narrow.linear1 (h : Narrow v M A F x) : Tiny v F (linear1 x) := by
  obtain ⟨_,_,_,_,_,_,s6,s7,_,_,_,s11⟩ := h.seeds
  have n0 : v (53/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 53 24 (by decide) (by decide)
  have n1 : v (49/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 8 (by decide) (by decide)
  have n2 : v (7/24:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  have n3 : v (47/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 47 4 (by decide) (by decide)
  have n4 : v (19/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 4 (by decide) (by decide)
  have n5 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have n6 : v (13/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13 8 (by decide) (by decide)
  have n7 : v (1/4:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 4 (by decide) (by decide)
  have n8 : v (225:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 225 (by decide)).le
  have n9 : v (15:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 15 (by decide)).le
  have n10 : v (5/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have n11 : v (1/16:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 16 (by decide) (by decide)
  have n12 : v (47/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 47 8 (by decide) (by decide)
  have n13 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  exact (((((((((((((((((((((((s6).right (h.y 30)).right (h.y 29)).right h.small_a).right h.small_a).right h.small_a).right h.small_z).right n0).add
    ((((s11).right (h.y 30)).right (h.y 29)).right n2)).add
    (((((((s6).right (h.y 30)).right (h.y 28)).right (h.y 27)).right h.small_z).right h.small_z).right n2)).add
    ((((((s7).right (h.y 30)).right (h.y 27)).right h.small_z).right h.small_z).right n5)).add
    (((((((s6).right (h.y 30)).right (h.y 26)).right h.small_b).right h.small_z).right h.small_z).right n5)).add
    ((((((s6).right (h.y 30)).right (h.y 25)).right h.small_a).right h.small_z).right n6)).add
    ((((((s7).right (h.y 30)).right h.small_a).right h.small_b).right h.small_z).right n9)).add
    (((((s6).right (h.y 30)).right h.small_e).right h.small_z).right n11)).add
    ((((s7).right (h.y 29)).right (h.y 28)).right n13)).add
    ((((((s6).right (h.y 29)).right (h.y 26)).right h.small_a).right h.small_z).right n6)).sub
    ((((((s7).right (h.y 30)).right (h.y 29)).right h.small_a).right h.small_z).right n1)).sub
    (((((((s6).right (h.y 30)).right (h.y 28)).right h.small_a).right h.small_b).right h.small_z).right n3)).sub
    ((((((((s6).right (h.y 30)).right (h.y 27)).right h.small_a).right h.small_a).right h.small_z).right h.small_z).right n4)).sub
    ((((((s6).right (h.y 30)).right (h.y 23)).right h.small_z).right h.small_z).right n7)).sub
    ((((((((s6).right (h.y 30)).right h.small_a).right h.small_a).right h.small_a).right h.small_b).right h.small_z).right n8)).sub
    ((((((s6).right (h.y 30)).right h.small_a).right h.g).right h.small_z).right n10)).sub
    ((((((s6).right (h.y 29)).right (h.y 28)).right h.small_a).right h.small_a).right n12)

#print axioms linear1
#print axioms Narrow.linear1

def linear2 (x : Raw K) :=
  x.d*x.y 29*x.a*x.a*(15/2)
    +x.d*x.y 28*x.b*(45)
    +x.d*x.y 27*x.a*x.z*(7)
    +1*x.y 26*x.a*x.b*x.z*(7)
    +1*x.y 25*x.a*x.a*(7/2)
    -1*x.y 29*x.y 24*(3/8)
    -1*x.y 29*x.a*x.a*x.a*x.a*(45/4)
    -1*x.y 28*x.y 28*x.b*(8)
    -1*x.y 28*x.y 27*x.a*x.z
    -1*x.y 28*x.a*x.a*x.b*(285)
    -1*x.y 28*x.g*(2)
    -1*x.y 27*x.y 26*x.z*x.z*(1/3)
    -1*x.y 27*x.a*x.a*x.a*x.z*(14/3)
    -x.z*x.f*x.y 27*(1/3)
    -x.d*x.y 25
    -1*x.y 24*x.b
    -1*x.y 23*x.a*x.z*(2)

theorem Narrow.linear2 (h : Narrow v M A F x) : Tiny v F (linear2 x) := by
  obtain ⟨_,_,_,_,_,_,s6,s7,_,_,_,s11⟩ := h.seeds
  have n0 : v (3/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  have n1 : v (45/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 45 4 (by decide) (by decide)
  have n2 : v (15/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 15 2 (by decide) (by decide)
  have n3 : v (8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 8 (by decide)).le
  have n4 : v (285:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 285 (by decide)).le
  have n5 : v (45:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 45 (by decide)).le
  have n6 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 2 (by decide)).le
  have n7 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have n8 : v (14/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 14 3 (by decide) (by decide)
  have n9 : v (7:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 7 (by decide)).le
  have n10 : v (7/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 2 (by decide) (by decide)
  exact ((((((((((((((((((((s7).right (h.y 29)).right h.small_a).right h.small_a).right n2).add
    ((((s7).right (h.y 28)).right h.small_b).right n5)).add
    (((((s7).right (h.y 27)).right h.small_a).right h.small_z).right n9)).add
    ((((((s6).right (h.y 26)).right h.small_a).right h.small_b).right h.small_z).right n9)).add
    (((((s6).right (h.y 25)).right h.small_a).right h.small_a).right n10)).sub
    ((((s6).right (h.y 29)).right (h.y 24)).right n0)).sub
    (((((((s6).right (h.y 29)).right h.small_a).right h.small_a).right h.small_a).right h.small_a).right n1)).sub
    (((((s6).right (h.y 28)).right (h.y 28)).right h.small_b).right n3)).sub
    (((((s6).right (h.y 28)).right (h.y 27)).right h.small_a).right h.small_z)).sub
    ((((((s6).right (h.y 28)).right h.small_a).right h.small_a).right h.small_b).right n4)).sub
    ((((s6).right (h.y 28)).right h.g).right n6)).sub
    ((((((s6).right (h.y 27)).right (h.y 26)).right h.small_z).right h.small_z).right n7)).sub
    (((((((s6).right (h.y 27)).right h.small_a).right h.small_a).right h.small_a).right h.small_z).right n8)).sub
    (((s11).right (h.y 27)).right n7)).sub
    ((s7).right (h.y 25))).sub
    (((s6).right (h.y 24)).right h.small_b)).sub
    (((((s6).right (h.y 23)).right h.small_a).right h.small_z).right n6)

#print axioms linear2
#print axioms Narrow.linear2

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 23000
open Upper
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation K Γ} {M A F : Γ} {x : Raw K}

def linear3 (x : Raw K) :=
  x.d*x.a*x.a*x.b*(780)
    +x.d*x.g*(5)
    -1*x.a*x.a*x.a*x.a*x.b*(370)
    -1*x.a*x.a*x.g*(15)
    -x.b*x.f*x.a*(40)
    -1*x.a*x.e*(5/2)
    -x.b*x.d*x.d*(60)

theorem Narrow.linear3 (h : Narrow v M A F x) : Tiny v F (linear3 x) := by
  obtain ⟨_,_,_,_,_,_,s6,s7,s8,_,s10,_⟩ := h.seeds
  have n0 : v (370:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 370 (by decide)).le
  have n1 : v (780:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 780 (by decide)).le
  have n2 : v (15:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 15 (by decide)).le
  have n3 : v (40:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 40 (by decide)).le
  have n4 : v (5/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 2 (by decide) (by decide)
  have n5 : v (60:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 60 (by decide)).le
  have n6 : v (5:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.nat 5 (by decide)).le
  exact ((((((((((s7).right h.small_a).right h.small_a).right h.small_b).right n1).add
    (((s7).right h.g).right n6)).sub
    (((((((s6).right h.small_a).right h.small_a).right h.small_a).right h.small_a).right h.small_b).right n0)).sub
    (((((s6).right h.small_a).right h.small_a).right h.g).right n2)).sub
    (((s10).right h.small_a).right n3)).sub
    ((((s6).right h.small_a).right h.small_e).right n4)).sub
    ((s8).right n5)

#print axioms linear3
#print axioms Narrow.linear3

theorem Narrow.odd [CharZero K] (h : Narrow v M A F x) {Y T V W P L : ℕ→K} (k : Upper.Source x Y T V W P L) :
    Tiny v F (d1 V W P L) := by
  have z : d1 V W P L=Critical.linear0 x+Critical.linear1 x+Critical.linear2 x+Critical.linear3 x := by
    unfold d1
    rw [k.solveL11,k.l6,k.l7,k.solveL8,k.solveL9,k.p9,k.solveV2,k.solveV3,k.solveV4,k.solveV5,k.solveW2,k.solveW3]
    unfold Critical.linear0 Critical.linear1 Critical.linear2 Critical.linear3
    ring
  rw [z]
  exact (((h.linear0).add h.linear1).add h.linear2).add h.linear3

#print axioms Narrow.odd

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
