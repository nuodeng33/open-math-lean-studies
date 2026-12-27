import SecondPoleLinkPeakExtraIdentity
import SecondPoleLinkPeakExtraWeight

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
variable {K : Type} [Field K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (μ : K) (Z : Γ)

def Minor (x : K) := v (μ^2*x)<Z

namespace Minor
variable {v μ Z} {x y : K}

theorem add (hx : Minor v μ Z x) (hy : Minor v μ Z y) : Minor v μ Z (x+y) := by
  unfold Minor
  rw [mul_add]
  exact v.map_add_lt hx hy

theorem sub (hx : Minor v μ Z x) (hy : Minor v μ Z y) : Minor v μ Z (x-y) := by
  unfold Minor
  rw [mul_sub]
  exact v.map_sub_lt hx hy

theorem right (hx : Minor v μ Z x) (hy : v y≤1) : Minor v μ Z (x*y) := by
  unfold Minor
  rw [←mul_assoc,map_mul]
  exact (mul_le_of_le_one_right zero_le hy).trans_lt hx

theorem single {z : K} (pos : 0<Z) (hx : v (μ*x)≤Z) (hz : SmallAt v μ z) :
    Minor v μ Z (x*z) := by
  unfold Minor
  rw [sq,mul_mul_mul_comm,map_mul,map_mul v μ z]
  exact (mul_le_mul_of_nonneg_right hx zero_le).trans_lt (mul_lt_of_lt_one_right pos hz)

theorem pair {z : K} (pos : 0<Z) (hx : v x≤Z) (hy : SmallAt v μ y) (hz : SmallAt v μ z) :
    Minor v μ Z (x*y*z) := by
  apply single pos _ hz
  rw [mul_left_comm,map_mul,map_mul]
  exact ((mul_le_mul_of_nonneg_right hx zero_le).trans_lt (mul_lt_of_lt_one_right pos hy)).le

end Minor

variable {v μ} (A B : Γ) (x : Input K)

structure Bounds (v : Valuation K Γ) (μ : K) (A B : Γ) (x : Input K) : Prop where
  pos : 0<A*B
  mu : v μ<1
  a : v x.a≤A
  b : v x.b≤B
  l : v x.z≤1
  label : ∀ j, v (x.y j)≤1
  scalar : ∀ k : ℕ, k≠0 → v (k:K)=1
  pair : v x.z≤A*B
  weak : v μ≤B
  strict : v μ*v x.z<A
  narrow : v μ*A^2<1
  cubic : v μ*A^2≤B
  high : v μ*v x.d<1

namespace Bounds
variable {A B x} (b : Bounds v μ A B x)
include b

theorem rational (n m : ℕ) (hn : n≠0) (hm : m≠0) : v ((n:K)/(m:K))≤1 := by
  rw [map_div₀,b.scalar _ hn,b.scalar _ hm,div_one]

theorem seeds :
    v (x.a*x.b)≤A*B ∧ v (μ*x.a)≤A*B ∧ v (μ*x.a^3)≤A*B ∧ v (μ*(x.z*x.b))≤A*B ∧
    SmallAt v μ 1 ∧ SmallAt v μ x.a ∧ SmallAt v μ (x.a^2) ∧ SmallAt v μ x.d := by
  have a2 : v μ*v x.a^2<1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le b.a _) zero_le).trans_lt b.narrow
  refine ⟨?_,?_,?_,?_,SmallAt.bounded b.mu (map_one v).le,SmallAt.first b.mu a2,
    by unfold SmallAt;rwa [map_pow],b.high⟩
  · rw [map_mul];exact mul_le_mul b.a b.b zero_le zero_le
  · rw [map_mul,mul_comm];exact mul_le_mul b.a b.weak zero_le zero_le
  · rw [map_mul,map_pow,pow_succ (v x.a) 2,←mul_assoc,mul_comm]
    exact mul_le_mul b.a
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le b.a _) zero_le).trans b.cubic)
      zero_le zero_le
  rw [←mul_assoc,map_mul,map_mul]
  exact mul_le_mul b.strict.le b.b zero_le zero_le

end Bounds

#print axioms Minor
#print axioms Minor.add
#print axioms Minor.sub
#print axioms Minor.right
#print axioms Minor.single
#print axioms Minor.pair
#print axioms Bounds
#print axioms Bounds.rational
#print axioms Bounds.seeds
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Window

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K : Type} [Field K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Input K}

def part0 (x : Input K) :=
  x.z*1*1*x.y 19
    +x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*(2965/6144)
    +x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*(4053/2048)
    +x.z*1*1*x.y 30*x.y 30*x.y 23*x.z*x.z*(5/8)
    +x.z*1*1*x.y 30*x.y 29*x.y 24*(101/96)
    +x.z*1*1*x.y 30*x.y 28*x.y 25*(4/3)
    +x.z*1*1*x.y 30*x.y 27*x.y 26*x.z*x.z*(13/12)
    +x.z*1*1*x.y 29*x.y 28*x.y 26*(4/3)
    +x.z*1*1*x.y 28*x.y 28*x.y 27*(2/3)
    -x.z*1*1*x.y 22*x.y 29*(5/8)
    -x.z*1*1*x.y 21*x.y 30*(5/8)
    -x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*(87731/196608)
    -x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*(835/1536)
    -x.z*1*1*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*(759/512)
    -x.z*1*1*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*(105/64)
    -x.z*1*1*x.y 30*x.y 29*x.y 28*x.y 28*(7/4)
    -x.z*1*1*x.y 28*x.y 23

theorem Bounds.part0 (h : Bounds v μ A B x) :
    Minor v μ (A*B) (part0 x) := by
  obtain ⟨_,_,_,_,s5,_,_,_⟩ := h.seeds
  have f0 := Minor.pair h.pos h.pair s5 s5
  have c0 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have c1 : v (87731/196608:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 87731 196608 (by decide) (by decide)
  have c2 : v (2965/6144:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2965 6144 (by decide) (by decide)
  have c3 : v (4053/2048:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4053 2048 (by decide) (by decide)
  have c4 : v (835/1536:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 835 1536 (by decide) (by decide)
  have c5 : v (759/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 759 512 (by decide) (by decide)
  have c6 : v (105/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 105 64 (by decide) (by decide)
  have c7 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have c8 : v (101/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 101 96 (by decide) (by decide)
  have c9 : v (4/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have c10 : v (13/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 13 12 (by decide) (by decide)
  have c11 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  exact (((((((((((((((((f0).right (h.label 19)).add
    (((((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c2)).add
    (((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.l)).right (h.l)).right c3)).add
    (((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 23)).right (h.l)).right (h.l)).right c0)).add
    (((((f0).right (h.label 30)).right (h.label 29)).right (h.label 24)).right c8)).add
    (((((f0).right (h.label 30)).right (h.label 28)).right (h.label 25)).right c9)).add
    (((((((f0).right (h.label 30)).right (h.label 27)).right (h.label 26)).right (h.l)).right (h.l)).right c10)).add
    (((((f0).right (h.label 29)).right (h.label 28)).right (h.label 26)).right c9)).add
    (((((f0).right (h.label 28)).right (h.label 28)).right (h.label 27)).right c11)).sub
    ((((f0).right (h.label 22)).right (h.label 29)).right c0)).sub
    ((((f0).right (h.label 21)).right (h.label 30)).right c0)).sub
    ((((((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c1)).sub
    ((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right (h.l)).right (h.l)).right c4)).sub
    ((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right (h.l)).right (h.l)).right c5)).sub
    ((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right (h.l)).right (h.l)).right c6)).sub
    ((((((f0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right c7)).sub
    (((f0).right (h.label 28)).right (h.label 23))

#print axioms part0
#print axioms Bounds.part0

def part1 (x : Input K) :=
  x.z*x.a^2*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(175/512)
    +x.z*x.a^2*1*x.y 30*x.y 29*x.y 28*(7/32)
    +x.z*x.a^2*1*x.y 30*x.y 25*(5/8)
    +x.z*x.a^2*1*x.y 29*x.y 26*(1/8)
    +x.z*x.a^2*x.a^2*x.y 27*(2/3)
    +x.z*x.d*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(27/64)
    +x.z*x.d*1*x.y 30*x.y 29*x.y 28*(21/32)
    +x.z*x.d*1*x.y 23
    -x.z*1*1*x.y 27*x.y 24*(2/3)
    -x.z*1*1*x.y 26*x.y 25*(2/3)
    -x.z*x.a^2*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(5/16)
    -x.z*x.a^2*1*x.y 28*x.y 27
    -x.z*x.a^2*x.a^2*x.y 30*x.y 29*(103/48)
    -x.z*x.d*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(203/512)
    -x.z*x.d*1*x.y 30*x.y 25*(3/4)
    -x.z*x.d*1*x.y 29*x.y 26*(3/4)
    -x.z*x.d*x.a^2*x.y 30*x.y 29*(21/8)

theorem Bounds.part1 (h : Bounds v μ A B x) :
    Minor v μ (A*B) (part1 x) := by
  obtain ⟨_,_,_,_,s5,_,s7,s8⟩ := h.seeds
  have f0 := Minor.pair h.pos h.pair s5 s5
  have f1 := Minor.pair h.pos h.pair s7 s5
  have f2 := Minor.pair h.pos h.pair s7 s7
  have f3 := Minor.pair h.pos h.pair s8 s5
  have f4 := Minor.pair h.pos h.pair s8 s7
  have c0 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have c1 : v (175/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 175 512 (by decide) (by decide)
  have c2 : v (5/16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 16 (by decide) (by decide)
  have c3 : v (7/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 32 (by decide) (by decide)
  have c4 : v (5/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have c5 : v (1/8:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 8 (by decide) (by decide)
  have c6 : v (103/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 103 48 (by decide) (by decide)
  have c7 : v (203/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 203 512 (by decide) (by decide)
  have c8 : v (27/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 64 (by decide) (by decide)
  have c9 : v (21/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have c10 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have c11 : v (21/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 8 (by decide) (by decide)
  exact (((((((((((((((((((((((f1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right c1).add
    (((((f1).right (h.label 30)).right (h.label 29)).right (h.label 28)).right c3)).add
    ((((f1).right (h.label 30)).right (h.label 25)).right c4)).add
    ((((f1).right (h.label 29)).right (h.label 26)).right c5)).add
    (((f2).right (h.label 27)).right c0)).add
    (((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right c8)).add
    (((((f3).right (h.label 30)).right (h.label 29)).right (h.label 28)).right c9)).add
    ((f3).right (h.label 23))).sub
    ((((f0).right (h.label 27)).right (h.label 24)).right c0)).sub
    ((((f0).right (h.label 26)).right (h.label 25)).right c0)).sub
    (((((((f1).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right c2)).sub
    (((f1).right (h.label 28)).right (h.label 27))).sub
    ((((f2).right (h.label 30)).right (h.label 29)).right c6)).sub
    ((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right c7)).sub
    ((((f3).right (h.label 30)).right (h.label 25)).right c10)).sub
    ((((f3).right (h.label 29)).right (h.label 26)).right c10)).sub
    ((((f4).right (h.label 30)).right (h.label 29)).right c11)

#print axioms part1
#print axioms Bounds.part1

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
