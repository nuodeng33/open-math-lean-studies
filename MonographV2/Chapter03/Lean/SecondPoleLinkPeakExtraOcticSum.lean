import SecondPoleLinkPeakExtraBounds

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Window.Octic
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
variable {K : Type} [Field K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Input K}

theorem paired {Z : Γ} {x y z : K}
    (p : 0<Z) (b : v x≤Z) (h : v μ*v y≤1) (l : SmallAt v μ z) :
    Minor v μ Z (x*y*z) := by
  apply Minor.single p _ l
  rw [mul_left_comm,map_mul,map_mul]
  exact (mul_le_of_le_one_right zero_le h).trans b

structure Bounds (v : Valuation K Γ) (μ : K) (A B : Γ) (x : Input K) : Prop where
  pos : 0<A*B
  mu : v μ<1
  a : v x.a≤A
  b : v x.b≤B
  z : v x.z<1
  label : ∀ j, v (x.y j)≤1
  scalar : ∀ k : ℕ, k≠0 → v (k:K)=1
  pair : v x.z≤A*B
  weak : v μ≤B
  first : v μ*v x.z≤A
  narrow : v μ*A^2<1
  cubic : v μ*A^2≤B
  high : v μ*v x.d≤1

namespace Bounds
variable (b : Bounds v μ A B x)
include b

theorem l : v x.z≤1 := b.z.le

theorem rational (n m : ℕ) (hn : n≠0) (hm : m≠0) : v ((n:K)/(m:K))≤1 := by
  rw [map_div₀,b.scalar _ hn,b.scalar _ hm,div_one]

theorem seeds :
    v (x.a*x.b)≤A*B ∧ v (μ*x.a)≤A*B ∧ v (μ*x.a^3)≤A*B ∧ v (μ*(x.z*x.b))≤A*B ∧
    SmallAt v μ 1 ∧ SmallAt v μ x.a ∧ SmallAt v μ (x.a^2) ∧
    v μ*v x.d≤1 ∧ SmallAt v μ (x.d*x.z) := by
  have a2 : v μ*v x.a^2<1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le b.a _) zero_le).trans_lt b.narrow
  refine ⟨?_,?_,?_,?_,SmallAt.bounded b.mu (map_one v).le,SmallAt.first b.mu a2,
    by unfold SmallAt;rwa [map_pow],b.high,?_⟩
  · rw [map_mul];exact mul_le_mul b.a b.b zero_le zero_le
  · rw [map_mul,mul_comm];exact mul_le_mul b.a b.weak zero_le zero_le
  · rw [map_mul,map_pow,pow_succ (v x.a) 2,←mul_assoc,mul_comm]
    exact mul_le_mul b.a
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le b.a _) zero_le).trans b.cubic)
      zero_le zero_le
  · rw [←mul_assoc,map_mul,map_mul]
    exact mul_le_mul b.first b.b zero_le zero_le
  unfold SmallAt
  rw [map_mul,←mul_assoc]
  exact (mul_le_of_le_one_left zero_le b.high).trans_lt b.z

end Bounds
#print axioms paired
#print axioms Bounds
#print axioms Bounds.l
#print axioms Bounds.rational
#print axioms Bounds.seeds
def part0 (x : Input K) :=
  x.z*1*1*x.y 19
    +x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*(2965/6144)
    +x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*(4053/2048)
    +x.z*1*1*x.y 30*x.y 30*x.y 23*x.z*x.z*(5/8)
    +x.z*1*1*x.y 30*x.y 29*x.y 24*(101/96)
    +x.z*1*1*x.y 30*x.y 28*x.y 25*(4/3)
    +x.z*1*1*x.y 30*x.y 27*x.y 26*x.z*x.z*(13/12)
    +x.z*1*1*x.y 29*x.y 28*x.y 26*(4/3)
    -x.z*1*1*x.y 22*x.y 29*(5/8)
    -x.z*1*1*x.y 21*x.y 30*(5/8)
    -x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*(87731/196608)
    -x.z*1*1*x.y 30*x.y 30*x.y 30*x.y 25*x.z*x.z*(835/1536)
    -x.z*1*1*x.y 30*x.y 30*x.y 29*x.y 26*x.z*x.z*(759/512)
    -x.z*1*1*x.y 30*x.y 30*x.y 28*x.y 27*x.z*x.z*(105/64)
    -x.z*1*1*x.y 30*x.y 29*x.y 28*x.y 28*(7/4)

theorem Bounds.part0 (h : Bounds v μ A B x) :
    Minor v μ (A*B) (part0 x) := by
  obtain ⟨_,_,_,_,s5,_,_,_,_⟩ := h.seeds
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
  exact (((((((((((((((f0).right (h.label 19)).add
    (((((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c2)).add
    (((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.l)).right (h.l)).right c3)).add
    (((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 23)).right (h.l)).right (h.l)).right c0)).add
    (((((f0).right (h.label 30)).right (h.label 29)).right (h.label 24)).right c8)).add
    (((((f0).right (h.label 30)).right (h.label 28)).right (h.label 25)).right c9)).add
    (((((((f0).right (h.label 30)).right (h.label 27)).right (h.label 26)).right (h.l)).right (h.l)).right c10)).add
    (((((f0).right (h.label 29)).right (h.label 28)).right (h.label 26)).right c9)).sub
    ((((f0).right (h.label 22)).right (h.label 29)).right c0)).sub
    ((((f0).right (h.label 21)).right (h.label 30)).right c0)).sub
    ((((((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c1)).sub
    ((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 25)).right (h.l)).right (h.l)).right c4)).sub
    ((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 26)).right (h.l)).right (h.l)).right c5)).sub
    ((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.label 27)).right (h.l)).right (h.l)).right c6)).sub
    ((((((f0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.label 28)).right c7)

#print axioms part0
#print axioms Bounds.part0

def part1 (x : Input K) :=
  x.z*1*1*x.y 28*x.y 28*x.y 27*(2/3)
    +x.z*x.a^2*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(175/512)
    +x.z*x.a^2*1*x.y 30*x.y 29*x.y 28*(7/32)
    +x.z*x.a^2*1*x.y 30*x.y 25*(5/8)
    +x.z*x.a^2*1*x.y 29*x.y 26*(1/8)
    +x.z*x.a^2*x.a^2*x.y 27*(2/3)
    +x.a*x.b*1*1*x.y 30*x.y 30*x.y 28*x.z*x.z*(271/32)
    +x.a*x.b*1*1*x.y 30*x.y 26*x.z*x.z*(9/4)
    -x.z*1*1*x.y 28*x.y 23
    -x.z*1*1*x.y 27*x.y 24*(2/3)
    -x.z*1*1*x.y 26*x.y 25*(2/3)
    -x.z*x.a^2*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(5/16)
    -x.z*x.a^2*1*x.y 28*x.y 27
    -x.z*x.a^2*x.a^2*x.y 30*x.y 29*(103/48)
    -x.a*x.b*1*1*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(1145/1024)

theorem Bounds.part1 (h : Bounds v μ A B x) :
    Minor v μ (A*B) (part1 x) := by
  obtain ⟨s1,_,_,_,s5,_,s7,_,_⟩ := h.seeds
  have f0 := Minor.pair h.pos h.pair s5 s5
  have f1 := Minor.pair h.pos h.pair s7 s5
  have f2 := Minor.pair h.pos h.pair s7 s7
  have f3 := Minor.pair h.pos s1 s5 s5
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
  have c7 : v (1145/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1145 1024 (by decide) (by decide)
  have c8 : v (271/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 271 32 (by decide) (by decide)
  have c9 : v (9/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 4 (by decide) (by decide)
  exact ((((((((((((((((((f0).right (h.label 28)).right (h.label 28)).right (h.label 27)).right c0).add
    ((((((((f1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right c1)).add
    (((((f1).right (h.label 30)).right (h.label 29)).right (h.label 28)).right c3)).add
    ((((f1).right (h.label 30)).right (h.label 25)).right c4)).add
    ((((f1).right (h.label 29)).right (h.label 26)).right c5)).add
    (((f2).right (h.label 27)).right c0)).add
    (((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.l)).right (h.l)).right c8)).add
    ((((((f3).right (h.label 30)).right (h.label 26)).right (h.l)).right (h.l)).right c9)).sub
    (((f0).right (h.label 28)).right (h.label 23))).sub
    ((((f0).right (h.label 27)).right (h.label 24)).right c0)).sub
    ((((f0).right (h.label 26)).right (h.label 25)).right c0)).sub
    (((((((f1).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right c2)).sub
    (((f1).right (h.label 28)).right (h.label 27))).sub
    ((((f2).right (h.label 30)).right (h.label 29)).right c6)).sub
    ((((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c7)

#print axioms part1
#print axioms Bounds.part1

def part2 (x : Input K) :=
  x.a*x.b*x.a*1*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*(615/64)
    +x.a*x.b*x.a*1*x.y 26*x.z*(3)
    +x.a*x.b*x.a^2*1*x.y 30*x.y 30*x.z*x.z*(75/8)
    +x.a*x.b*x.a^2*x.a^2*(12)
    +x.a*1*x.y 21
    +x.a*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*x.z*x.z*(11081/24576)
    +x.a*1*x.y 30*x.y 30*x.y 25*x.z*x.z*(39/64)
    +x.a*1*x.y 30*x.y 29*x.y 26*x.z*x.z*(137/96)
    -x.a*x.b*1*1*x.y 28*x.y 28*(16)
    -x.a*x.b*1*1*x.y 24*(2)
    -x.a*x.b*x.a*1*x.y 30*x.y 28*x.z*(123/4)
    -x.a*x.b*x.a^2*1*x.y 28*(70)
    -x.a*x.b*x.a^2*x.a*x.y 30*x.z*(125/2)
    -x.a*1*x.y 30*x.y 30*x.y 30*x.y 27*x.z*x.z*x.z*x.z*(23/48)
    -x.a*1*x.y 30*x.y 30*x.y 29*x.y 28*x.z*x.z*(833/768)

theorem Bounds.part2 (h : Bounds v μ A B x) :
    Minor v μ (A*B) (part2 x) := by
  obtain ⟨s1,s2,_,_,s5,s6,s7,_,_⟩ := h.seeds
  have f0 := Minor.pair h.pos s1 s5 s5
  have f1 := Minor.pair h.pos s1 s6 s5
  have f2 := Minor.pair h.pos s1 s7 s5
  have f3 := Minor.pair h.pos s1 s7 s6
  have f4 := Minor.pair h.pos s1 s7 s7
  have f5 := Minor.single h.pos s2 s5
  have c0 : v (16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 16 (by decide)).le
  have c1 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have c2 : v (615/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 615 64 (by decide) (by decide)
  have c3 : v (123/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 123 4 (by decide) (by decide)
  have c4 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have c5 : v (75/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 75 8 (by decide) (by decide)
  have c6 : v (70:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 70 (by decide)).le
  have c7 : v (125/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 125 2 (by decide) (by decide)
  have c8 : v (12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 12 (by decide)).le
  have c9 : v (11081/24576:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11081 24576 (by decide) (by decide)
  have c10 : v (23/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 48 (by decide) (by decide)
  have c11 : v (833/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 833 768 (by decide) (by decide)
  have c12 : v (39/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 39 64 (by decide) (by decide)
  have c13 : v (137/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 137 96 (by decide) (by decide)
  exact (((((((((((((((((((((f1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right (h.l)).right c2).add
    ((((f1).right (h.label 26)).right (h.l)).right c4)).add
    ((((((f2).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right c5)).add
    ((f4).right c8)).add
    ((f5).right (h.label 21))).add
    (((((((((((f5).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c9)).add
    (((((((f5).right (h.label 30)).right (h.label 30)).right (h.label 25)).right (h.l)).right (h.l)).right c12)).add
    (((((((f5).right (h.label 30)).right (h.label 29)).right (h.label 26)).right (h.l)).right (h.l)).right c13)).sub
    ((((f0).right (h.label 28)).right (h.label 28)).right c0)).sub
    (((f0).right (h.label 24)).right c1)).sub
    (((((f1).right (h.label 30)).right (h.label 28)).right (h.l)).right c3)).sub
    (((f2).right (h.label 28)).right c6)).sub
    ((((f3).right (h.label 30)).right (h.l)).right c7)).sub
    ((((((((((f5).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c10)).sub
    ((((((((f5).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.l)).right (h.l)).right c11)

#print axioms part2
#print axioms Bounds.part2

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Window.Octic


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Window.Octic
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
variable {K : Type} [Field K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {μ : K} {A B : Γ} {x : Input K}
def part3 (x : Input K) :=
  x.a*1*x.y 30*x.y 28*x.y 27*x.z*x.z*(7/12)
    +x.a*(x.d*x.z)*x.y 30*x.y 27*x.z*(9/4)
    +x.a^3*1*x.y 30*x.y 30*x.y 29*x.z*x.z*(221/192)
    +x.z*x.b*1*x.y 22
    +x.z*x.b*1*x.y 30*x.y 30*x.y 30*x.y 30*x.y 30*x.z*x.z*x.z*x.z*(399/8192)
    +x.z*x.b*1*x.y 30*x.y 30*x.y 26*x.z*x.z*(27/64)
    -x.a*1*x.y 30*x.y 23*x.z*x.z
    -x.a*1*x.y 29*x.y 24*(3/4)
    -x.a*1*x.y 27*x.y 26*x.z*x.z*(2/3)
    -x.a*(x.d*x.z)*x.y 30*x.y 30*x.y 29*x.z*(133/64)
    -x.a^3*1*x.y 30*x.y 27*x.z*x.z*(2/3)
    -x.a^3*1*x.y 29*x.y 28*(19/12)
    -x.a^3*1*x.y 25*(1/3)
    -x.a^3*x.a^2*x.y 29*(1/2)
    -x.z*x.b*1*x.y 30*x.y 30*x.y 30*x.y 28*x.z*x.z*(49/256)

theorem Bounds.part3 (h : Bounds v μ A B x) :
    Minor v μ (A*B) (part3 x) := by
  obtain ⟨_,s2,s3,s4,s5,_,s7,_,s9⟩ := h.seeds
  have f0 := Minor.single h.pos s2 s5
  have f1 := Minor.single h.pos s2 s9
  have f2 := Minor.single h.pos s3 s5
  have f3 := Minor.single h.pos s3 s7
  have f4 := Minor.single h.pos s4 s5
  have c0 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have c1 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have c2 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have c3 : v (133/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 133 64 (by decide) (by decide)
  have c4 : v (9/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 4 (by decide) (by decide)
  have c5 : v (221/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 221 192 (by decide) (by decide)
  have c6 : v (19/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 12 (by decide) (by decide)
  have c7 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have c8 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have c9 : v (399/8192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 399 8192 (by decide) (by decide)
  have c10 : v (49/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 256 (by decide) (by decide)
  have c11 : v (27/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 64 (by decide) (by decide)
  exact ((((((((((((((((((((f0).right (h.label 30)).right (h.label 28)).right (h.label 27)).right (h.l)).right (h.l)).right c0).add
    (((((f1).right (h.label 30)).right (h.label 27)).right (h.l)).right c4)).add
    (((((((f2).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right c5)).add
    ((f4).right (h.label 22))).add
    (((((((((((f4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c9)).add
    (((((((f4).right (h.label 30)).right (h.label 30)).right (h.label 26)).right (h.l)).right (h.l)).right c11)).sub
    (((((f0).right (h.label 30)).right (h.label 23)).right (h.l)).right (h.l))).sub
    ((((f0).right (h.label 29)).right (h.label 24)).right c1)).sub
    ((((((f0).right (h.label 27)).right (h.label 26)).right (h.l)).right (h.l)).right c2)).sub
    ((((((f1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right c3)).sub
    ((((((f2).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right c2)).sub
    ((((f2).right (h.label 29)).right (h.label 28)).right c6)).sub
    (((f2).right (h.label 25)).right c7)).sub
    (((f3).right (h.label 29)).right c8)).sub
    ((((((((f4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.l)).right (h.l)).right c10)

#print axioms part3
#print axioms Bounds.part3

def part4 (x : Input K) :=
  x.z*x.d*1*x.y 30*x.y 30*x.y 27*x.z*x.z*(27/64)
    +x.z*x.d*1*x.y 30*x.y 29*x.y 28*(21/32)
    +x.z*x.d*1*x.y 23
    +x.z*x.d*x.a^2*x.y 27*(3)
    +x.a*x.b*x.d*1*x.y 28*(90)
    +x.a*x.b*x.d*x.a*x.y 30*x.z*(75)
    +x.a*x.b*x.d*x.a^2*(200)
    -x.z*x.b*1*x.y 30*x.y 24*(3/4)
    -x.z*x.b*(x.d*x.z)*x.y 30*x.y 30*x.y 30*x.z*(35/64)
    -x.z*x.d*1*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(203/512)
    -x.z*x.d*1*x.y 30*x.y 25*(3/4)
    -x.z*x.d*1*x.y 29*x.y 26*(3/4)
    -x.z*x.d*x.a^2*x.y 30*x.y 29*(21/8)
    -x.a*x.b*x.d*1*x.y 30*x.y 30*x.z*x.z*(225/8)

theorem Bounds.part4 (h : Bounds v μ A B x) :
    Minor v μ (A*B) (part4 x) := by
  obtain ⟨s1,_,_,s4,s5,s6,s7,s8,s9⟩ := h.seeds
  have f0 := Minor.single h.pos s4 s5
  have f1 := Minor.single h.pos s4 s9
  have f2 := paired h.pos h.pair s8 s5
  have f3 := paired h.pos h.pair s8 s7
  have f4 := paired h.pos s1 s8 s5
  have f5 := paired h.pos s1 s8 s6
  have f6 := paired h.pos s1 s8 s7
  have c0 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have c1 : v (35/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 64 (by decide) (by decide)
  have c2 : v (203/512:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 203 512 (by decide) (by decide)
  have c3 : v (27/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 64 (by decide) (by decide)
  have c4 : v (21/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have c5 : v (21/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 21 8 (by decide) (by decide)
  have c6 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have c7 : v (225/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 225 8 (by decide) (by decide)
  have c8 : v (90:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 90 (by decide)).le
  have c9 : v (75:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 75 (by decide)).le
  have c10 : v (200:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 200 (by decide)).le
  exact (((((((((((((((((((f2).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right c3).add
    (((((f2).right (h.label 30)).right (h.label 29)).right (h.label 28)).right c4)).add
    ((f2).right (h.label 23))).add
    (((f3).right (h.label 27)).right c6)).add
    (((f4).right (h.label 28)).right c8)).add
    ((((f5).right (h.label 30)).right (h.l)).right c9)).add
    ((f6).right c10)).sub
    ((((f0).right (h.label 30)).right (h.label 24)).right c0)).sub
    ((((((f1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.l)).right c1)).sub
    ((((((((f2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right c2)).sub
    ((((f2).right (h.label 30)).right (h.label 25)).right c0)).sub
    ((((f2).right (h.label 29)).right (h.label 26)).right c0)).sub
    ((((f3).right (h.label 30)).right (h.label 29)).right c5)).sub
    ((((((f4).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right c7)

#print axioms part4
#print axioms Bounds.part4

def leading (x : Input K) :=
  x.d^2*(120*x.a*x.b+x.z*(x.y 27-7*x.y 30*x.y 29/8))+
  2*x.d*(x.a*(x.y 25-7*x.y 29*x.y 28/8)+20*x.a^3*(-x.y 29/8)+
    x.b*x.z*(x.y 26-7*x.y 30*x.y 28/8))

theorem identity [CharZero K] (x : Input K) :
    Source.reduced x+leading x=part0 x+part1 x+part2 x+part3 x+part4 x := by
  unfold Source.reduced leading part0 part1 part2 part3 part4
  ring

theorem Bounds.minor [CharZero K] (h : Bounds v μ A B x) :
    Minor v μ (A*B) (Source.reduced x+leading x) := by
  rw [identity]
  exact (((h.part0.add h.part1).add h.part2).add h.part3).add h.part4

#print axioms leading
#print axioms identity
#print axioms Bounds.minor

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Window.Octic
