import SecondPoleLinkPeakExtraTerms

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K : Type} [Field K]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {μ : K} {A B Δ : Γ} {x : Input K}

/-- The intermediate chart has a smaller origin than the coarse octic
region. Use the same exact five blocks with one extra factor Δ. -/
structure Directional (v : Valuation K Γ) (μ : K) (A B Δ : Γ) (x : Input K) : Prop where
  pos : 0<A*B
  plus : 0<Δ
  small : Δ<1
  mu : v μ≤Δ
  a : v x.a≤Δ*A
  b : v x.b≤Δ*B
  short : A≤1
  l : v x.z≤1
  label : ∀ j, v (x.y j)≤1
  scalar : ∀ k : ℕ, k≠0 → v (k:K)=1
  pair : v x.z≤A*B
  weak : v μ≤B
  first : v μ*v x.z≤A
  high : v (μ*x.d)≤Δ

namespace Directional

theorem one {Z : Γ} {x y : K} (p : 0<Z) (d : Δ<1) (u : 0<Δ)
    (a : v (μ*x)≤Δ*Z) (b : v (μ*y)≤Δ) :
    Minor v μ (Δ*Z) (x*y) := by
  exact Minor.single (mul_pos u p) a (by unfold SmallAt;rw [←map_mul];exact b.trans_lt d)

theorem two {Z : Γ} {x y z : K} (p : 0<Z) (d : Δ<1) (u : 0<Δ)
    (a : v x≤Z) (b : v (μ*y)≤Δ) (c : v (μ*z)≤Δ) :
    Minor v μ (Δ*Z) (x*y*z) := by
  refine one p d u ?_ c
  rw [mul_left_comm,map_mul,mul_comm Δ]
  exact mul_le_mul a b zero_le zero_le

theorem rational (b : Directional v μ A B Δ x) (n m : ℕ) (hn : n≠0) (hm : m≠0) :
    v ((n:K)/(m:K))≤1 := by
  rw [map_div₀,b.scalar _ hn,b.scalar _ hm,div_one]

theorem seeds (b : Directional v μ A B Δ x) :
    v (x.a*x.b)≤A*B ∧ v (μ*x.a)≤Δ*(A*B) ∧ v (μ*x.a^3)≤Δ*(A*B) ∧ v (μ*(x.z*x.b))≤Δ*(A*B) ∧
    v (μ*1)≤Δ ∧ v (μ*x.a)≤Δ ∧ v (μ*x.a^2)≤Δ ∧ v (μ*x.d)≤Δ := by
  have a := b.a.trans (mul_le_of_le_one_left zero_le b.small.le)
  have l := a.trans b.short
  have bb := b.b.trans (mul_le_of_le_one_left zero_le b.small.le)
  have m : v (μ*x.a)≤Δ*(A*B) := by
    rw [map_mul,mul_comm,←mul_assoc]
    exact mul_le_mul b.a b.weak zero_le zero_le
  refine ⟨by rw [map_mul];exact mul_le_mul a bb zero_le zero_le,m,?_,?_,by rw [mul_one];exact b.mu,
    ?_,?_,b.high⟩
  · rw [pow_succ',←mul_assoc,map_mul,map_pow]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le l)).trans m
  · rw [←mul_assoc,map_mul,map_mul v μ x.z,mul_left_comm Δ]
    exact mul_le_mul b.first b.b zero_le zero_le
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le l).trans b.mu
  rw [map_mul,map_pow]
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le l)).trans b.mu

#print axioms one
#print axioms two
#print axioms rational
#print axioms seeds
end Directional
#print axioms Directional

theorem Directional.part0 (h : Directional v μ A B Δ x) :
    Minor v μ (Δ*(A*B)) (part0 x) := by
  obtain ⟨_,_,_,_,s5,_,_,_⟩ := h.seeds
  have f0 := Directional.two h.pos h.small h.plus h.pair s5 s5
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

#print axioms Directional.part0

theorem Directional.part1 (h : Directional v μ A B Δ x) :
    Minor v μ (Δ*(A*B)) (part1 x) := by
  obtain ⟨_,_,_,_,s5,_,s7,s8⟩ := h.seeds
  have f0 := Directional.two h.pos h.small h.plus h.pair s5 s5
  have f1 := Directional.two h.pos h.small h.plus h.pair s7 s5
  have f2 := Directional.two h.pos h.small h.plus h.pair s7 s7
  have f3 := Directional.two h.pos h.small h.plus h.pair s8 s5
  have f4 := Directional.two h.pos h.small h.plus h.pair s8 s7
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

#print axioms Directional.part1

theorem Directional.part2 (h : Directional v μ A B Δ x) :
    Minor v μ (Δ*(A*B)) (part2 x) := by
  obtain ⟨s1,_,_,_,s5,s6,s7,s8⟩ := h.seeds
  have f0 := Directional.two h.pos h.small h.plus h.pair s8 s7
  have f1 := Directional.two h.pos h.small h.plus h.pair s8 s8
  have f2 := Directional.two h.pos h.small h.plus s1 s5 s5
  have f3 := Directional.two h.pos h.small h.plus s1 s6 s5
  have f4 := Directional.two h.pos h.small h.plus s1 s7 s5
  have f5 := Directional.two h.pos h.small h.plus s1 s7 s6
  have f6 := Directional.two h.pos h.small h.plus s1 s7 s7
  have f7 := Directional.two h.pos h.small h.plus s1 s8 s5
  have c0 : v (3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 3 (by decide)).le
  have c1 : v (7/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have c2 : v (1145/1024:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 1145 1024 (by decide) (by decide)
  have c3 : v (271/32:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 271 32 (by decide) (by decide)
  have c4 : v (9/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 4 (by decide) (by decide)
  have c5 : v (16:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 16 (by decide)).le
  have c6 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  have c7 : v (615/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 615 64 (by decide) (by decide)
  have c8 : v (123/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 123 4 (by decide) (by decide)
  have c9 : v (75/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 75 8 (by decide) (by decide)
  have c10 : v (70:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 70 (by decide)).le
  have c11 : v (125/2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 125 2 (by decide) (by decide)
  have c12 : v (12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 12 (by decide)).le
  have c13 : v (225/8:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 225 8 (by decide) (by decide)
  have c14 : v (90:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 90 (by decide)).le
  exact ((((((((((((((((((f0).right (h.label 27)).right c0).add
    ((((f1).right (h.label 30)).right (h.label 29)).right c1)).add
    (((((((f2).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.l)).right (h.l)).right c3)).add
    ((((((f2).right (h.label 30)).right (h.label 26)).right (h.l)).right (h.l)).right c4)).add
    ((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right (h.l)).right c7)).add
    ((((f3).right (h.label 26)).right (h.l)).right c0)).add
    ((((((f4).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right c9)).add
    ((f6).right c12)).add
    (((f7).right (h.label 28)).right c14)).sub
    ((f1).right (h.label 27))).sub
    ((((((((((f2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c2)).sub
    ((((f2).right (h.label 28)).right (h.label 28)).right c5)).sub
    (((f2).right (h.label 24)).right c6)).sub
    (((((f3).right (h.label 30)).right (h.label 28)).right (h.l)).right c8)).sub
    (((f4).right (h.label 28)).right c10)).sub
    ((((f5).right (h.label 30)).right (h.l)).right c11)).sub
    ((((((f7).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right c13)

#print axioms Directional.part2

theorem Directional.part3 (h : Directional v μ A B Δ x) :
    Minor v μ (Δ*(A*B)) (part3 x) := by
  obtain ⟨s1,s2,_,_,s5,s6,s7,s8⟩ := h.seeds
  have f0 := Directional.two h.pos h.small h.plus s1 s8 s6
  have f1 := Directional.two h.pos h.small h.plus s1 s8 s7
  have f2 := Directional.two h.pos h.small h.plus s1 s8 s8
  have f3 := Directional.one h.pos h.small h.plus s2 s5
  have f4 := Directional.one h.pos h.small h.plus s2 s8
  have c0 : v (75:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 75 (by decide)).le
  have c1 : v (200:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 200 (by decide)).le
  have c2 : v (120:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 120 (by decide)).le
  have c3 : v (11081/24576:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 11081 24576 (by decide) (by decide)
  have c4 : v (23/48:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 23 48 (by decide) (by decide)
  have c5 : v (833/768:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 833 768 (by decide) (by decide)
  have c6 : v (39/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 39 64 (by decide) (by decide)
  have c7 : v (137/96:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 137 96 (by decide) (by decide)
  have c8 : v (7/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have c9 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have c10 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have c11 : v (133/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 133 64 (by decide) (by decide)
  have c12 : v (9/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 9 4 (by decide) (by decide)
  have c13 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have c14 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  exact (((((((((((((((((((f0).right (h.label 30)).right (h.l)).right c0).add
    ((f1).right c1)).add
    ((f3).right (h.label 21))).add
    (((((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c3)).add
    (((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 25)).right (h.l)).right (h.l)).right c6)).add
    (((((((f3).right (h.label 30)).right (h.label 29)).right (h.label 26)).right (h.l)).right (h.l)).right c7)).add
    (((((((f3).right (h.label 30)).right (h.label 28)).right (h.label 27)).right (h.l)).right (h.l)).right c8)).add
    ((((((f4).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right c12)).add
    ((((f4).right (h.label 29)).right (h.label 28)).right c13)).sub
    ((f2).right c2)).sub
    ((((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c4)).sub
    ((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.label 28)).right (h.l)).right (h.l)).right c5)).sub
    (((((f3).right (h.label 30)).right (h.label 23)).right (h.l)).right (h.l))).sub
    ((((f3).right (h.label 29)).right (h.label 24)).right c9)).sub
    ((((((f3).right (h.label 27)).right (h.label 26)).right (h.l)).right (h.l)).right c10)).sub
    (((((((f4).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right c11)).sub
    (((f4).right (h.label 25)).right c14)

#print axioms Directional.part3

theorem Directional.part4 (h : Directional v μ A B Δ x) :
    Minor v μ (Δ*(A*B)) (part4 x) := by
  obtain ⟨_,_,s3,s4,s5,_,s7,s8⟩ := h.seeds
  have f0 := Directional.one h.pos h.small h.plus s3 s5
  have f1 := Directional.one h.pos h.small h.plus s3 s7
  have f2 := Directional.one h.pos h.small h.plus s3 s8
  have f3 := Directional.one h.pos h.small h.plus s4 s5
  have f4 := Directional.one h.pos h.small h.plus s4 s8
  have c0 : v (221/192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 221 192 (by decide) (by decide)
  have c1 : v (2/3:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have c2 : v (19/12:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 19 12 (by decide) (by decide)
  have c3 : v (1/3:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 3 (by decide) (by decide)
  have c4 : v (1/2:K)≤1 := by
    simpa only [Nat.cast_ofNat,Nat.cast_one] using h.rational 1 2 (by decide) (by decide)
  have c5 : v (5:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 5 (by decide)).le
  have c6 : v (399/8192:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 399 8192 (by decide) (by decide)
  have c7 : v (49/256:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 49 256 (by decide) (by decide)
  have c8 : v (27/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 27 64 (by decide) (by decide)
  have c9 : v (3/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have c10 : v (35/64:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 35 64 (by decide) (by decide)
  have c11 : v (7/4:K)≤1 := by
    simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have c12 : v (2:K)≤1 := by
    simpa only [Nat.cast_ofNat] using (h.scalar 2 (by decide)).le
  exact (((((((((((((((((((f0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right (h.l)).right (h.l)).right c0).add
    (((f2).right (h.label 29)).right c5)).add
    ((f3).right (h.label 22))).add
    (((((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right (h.l)).right (h.l)).right c6)).add
    (((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 26)).right (h.l)).right (h.l)).right c8)).add
    ((((f4).right (h.label 30)).right (h.label 28)).right c11)).sub
    ((((((f0).right (h.label 30)).right (h.label 27)).right (h.l)).right (h.l)).right c1)).sub
    ((((f0).right (h.label 29)).right (h.label 28)).right c2)).sub
    (((f0).right (h.label 25)).right c3)).sub
    (((f1).right (h.label 29)).right c4)).sub
    ((((((((f3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 28)).right (h.l)).right (h.l)).right c7)).sub
    ((((f3).right (h.label 30)).right (h.label 24)).right c9)).sub
    (((((((f4).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.l)).right (h.l)).right c10)).sub
    (((f4).right (h.label 26)).right c12)

#print axioms Directional.part4


theorem Directional.minor [CharZero K] (h : Directional v μ A B Δ x) :
    Minor v μ (Δ*(A*B)) (Source.reduced x) := by
  rw [residual_sum]
  exact ((((h.part0).add h.part1).add h.part2).add h.part3).add h.part4

#print axioms Directional.minor
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
