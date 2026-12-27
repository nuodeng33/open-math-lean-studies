import SecondPoleLinkPeakExtraOcticRec2
import SecondPoleLinkPeakExtraOcticBox

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 7300000
set_option maxRecDepth 38000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}
variable {A B C Z : ℕ→K}
variable [chK : CharZero K]
include chK
omit chK in
theorem Data.eight (h : Data v μ δ I J x Y T V W P L) : v 8=1 := by
  simpa only [Nat.cast_ofNat] using h.scale.num 8 (by decide)

#print axioms Data.eight

theorem Chain.c2 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 2 (C 2) (1/8*x.y 30*x.z- 5*x.a)
      (0) := by
  have w1 := (s.b2 l h).sub (h.w2)
  apply (w1).adjust
  · linear_combination s.eqC2
  · ring
  ring

#print axioms Chain.c2

theorem Chain.c3 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 3 (C 1) (1/8*x.y 29- 5*x.b)
      (0) := by
  have w1 := (s.b3 l h).sub (h.w3)
  apply (w1).adjust
  · linear_combination s.eqC3
  · ring
  ring

#print axioms Chain.c3

theorem Chain.c4 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 4 (C 0) (5*(μ*x.d))
      (41/64*x.y 30^2*x.z^2- 5/4*x.y 30*x.a*x.z- 2*x.y 28- 15*x.a^2) := by
  have w1 := ((s.b2 l h).cross (h.v2) h.scale (by decide) (by decide)).add (s.b4 l h)
  have w2 := (w1).sub ((s.b2 l h).cross (h.w2) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((s.c2 l h).cross (h.v2) h.scale (by decide) (by decide))
  have w4 := (w3).sub (h.v4)
  apply (w4).adjust
  · linear_combination s.eqC4
  · ring
  ring

#print axioms Chain.c4

theorem Chain.z9 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 9 (Z 2) (35/24*x.y 30*x.y 29*(μ*x.d)*x.z- 5*x.y 30*x.b*(μ*x.d)*x.z+5/24*x.y 30*(μ*x.g)*x.z
     - 5*x.y 29*x.a*(μ*x.d)+5/24*x.y 29*(μ*x.f)- 5/3*x.y 27*(μ*x.d)*x.z+200*x.a*x.b*(μ*x.d)
     - 25/3*x.a*(μ*x.g)- 25/3*x.b*(μ*x.f))
      (7/48*x.y 30^3*x.y 29*x.z^3- 25/192*x.y 30^3*x.b*x.z^3+31/192*x.y 30^2*x.y 29*x.a*x.z^2
     - 35/192*x.y 30^2*x.y 27*x.z^3+45/2*x.y 30^2*x.a*x.b*x.z^2- 49/96*x.y 30*x.y 29*x.y 28*x.z
     +5/12*x.y 30*x.y 29*x.a^2*x.z+5/12*x.y 30*x.y 28*x.b*x.z- 3/4*x.y 30*x.y 27*x.a*x.z^2
     - 1/24*x.y 30*x.y 25*x.z- 55*x.y 30*x.a^2*x.b*x.z+5/12*x.y 29*x.y 28*x.a- 1/24*x.y 29*x.y 26*x.z
     - 25/3*x.y 29*x.a^3+2/3*x.y 28*x.y 27*x.z- 70*x.y 28*x.a*x.b+5/3*x.y 27*x.a^2*x.z
     +5/3*x.y 26*x.b*x.z+5/3*x.y 25*x.a+400/3*x.a^3*x.b) := by
  have w1 := ((s.b6 l h).mul (h.v3) h.scale (by decide) (by decide)).add ((s.b7 l h).mul (h.v2) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((s.b6 l h).mul (h.w3) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((s.b7 l h).mul (h.w2) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((s.c2 l h).mul (h.v7) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((s.c3 l h).mul (h.v6) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((s.c4 l h).mul (h.v5) h.scale (by decide) (by decide))
  apply (w6).adjust
  · linear_combination s.eqZ9
  · ring
  ring

#print axioms Chain.z9

theorem Chain.m17 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 17 (8*Z 0-Y 30*Upper.d0 V P-Y 29*Upper.c0 V P) (- 35/3*x.y 30*x.y 29*(μ*x.d)^3*x.z+40/3*x.y 27*(μ*x.d)^3*x.z+4800*x.a*x.b*(μ*x.d)^3
     - 272*x.a*(μ*x.d)^2*(μ*x.g)- 272*x.b*(μ*x.d)^2*(μ*x.f)+16*(μ*x.d)*(μ*x.f)*(μ*x.g))
      (203/32*x.y 30^3*x.y 29*(μ*x.d)^2*x.z^3+315/16*x.y 30^3*x.b*(μ*x.d)^2*x.z^3
     - 35/24*x.y 30^3*(μ*x.d)*(μ*x.g)*x.z^3+1141/16*x.y 30^2*x.y 29*x.a*(μ*x.d)^2*x.z^2
     - 119/24*x.y 30^2*x.y 29*(μ*x.d)*(μ*x.f)*x.z^2- 27/4*x.y 30^2*x.y 27*(μ*x.d)^2*x.z^3
     +1575*x.y 30^2*x.a*x.b*(μ*x.d)^2*x.z^2- 237/4*x.y 30^2*x.a*(μ*x.d)*(μ*x.g)*x.z^2
     - 237/4*x.y 30^2*x.b*(μ*x.d)*(μ*x.f)*x.z^2+3/2*x.y 30^2*(μ*x.f)*(μ*x.g)*x.z^2
     - 21/2*x.y 30*x.y 29*x.y 28*(μ*x.d)^2*x.z+175*x.y 30*x.y 29*x.a^2*(μ*x.d)^2*x.z
     - 70/3*x.y 30*x.y 29*x.a*(μ*x.d)*(μ*x.f)*x.z+7/9*x.y 30*x.y 29*(μ*x.f)^2*x.z
     - 63*x.y 30*x.y 28*x.b*(μ*x.d)^2*x.z+14/3*x.y 30*x.y 28*(μ*x.d)*(μ*x.g)*x.z
     - 77*x.y 30*x.y 27*x.a*(μ*x.d)^2*x.z^2+16/3*x.y 30*x.y 27*(μ*x.d)*(μ*x.f)*x.z^2
     +12*x.y 30*x.y 25*(μ*x.d)^2*x.z- 5220*x.y 30*x.a^2*x.b*(μ*x.d)^2*x.z
     +188*x.y 30*x.a^2*(μ*x.d)*(μ*x.g)*x.z+308*x.y 30*x.a*x.b*(μ*x.d)*(μ*x.f)*x.z
     - 8*x.y 30*x.a*(μ*x.f)*(μ*x.g)*x.z- 3*x.y 30*x.b*(μ*x.f)^2*x.z- 63*x.y 29*x.y 28*x.a*(μ*x.d)^2
     +14/3*x.y 29*x.y 28*(μ*x.d)*(μ*x.f)+12*x.y 29*x.y 26*(μ*x.d)^2*x.z- 380*x.y 29*x.a^3*(μ*x.d)^2
     +40*x.y 29*x.a^2*(μ*x.d)*(μ*x.f)- x.y 29*x.a*(μ*x.f)^2- 5040*x.y 28*x.a*x.b*(μ*x.d)^2
     +192*x.y 28*x.a*(μ*x.d)*(μ*x.g)+192*x.y 28*x.b*(μ*x.d)*(μ*x.f)- 16/3*x.y 28*(μ*x.f)*(μ*x.g)
     - 200*x.y 27*x.a^2*(μ*x.d)^2*x.z+80/3*x.y 27*x.a*(μ*x.d)*(μ*x.f)*x.z- 8/9*x.y 27*(μ*x.f)^2*x.z
     +72*x.y 26*x.b*(μ*x.d)^2*x.z- 16/3*x.y 26*(μ*x.d)*(μ*x.g)*x.z+72*x.y 25*x.a*(μ*x.d)^2
     - 16/3*x.y 25*(μ*x.d)*(μ*x.f)- 16*x.y 23*(μ*x.d)^2*x.z- 23040*x.a^3*x.b*(μ*x.d)^2
     +1168/3*x.a^3*(μ*x.d)*(μ*x.g)+2736*x.a^2*x.b*(μ*x.d)*(μ*x.f)- 32*x.a^2*(μ*x.f)*(μ*x.g)
     - 224/3*x.a*x.b*(μ*x.f)^2) := by
  have y2 : Mark v μ δ I J 2 (Y 30) (x.y 30*x.z) 0 := h.tag 30
  have y3 : Mark v μ δ I J 3 (Y 29) (x.y 29) 0 := h.tag 29
  have w1 := ((s.z17 l h).times h.eight).sub ((y2).mul (h.d0) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((y3).mul (h.c0) h.scale (by decide) (by decide))
  apply (w2).adjust
  · ring
  · ring
  ring

#print axioms Chain.m17

theorem Chain.m13 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 13 (8*Z 1-Y 30*Upper.d1 V W P L-Y 29*Upper.c1 V W L) (7*x.y 30*x.y 29*(μ*x.d)^2*x.z- 8*x.y 27*(μ*x.d)^2*x.z+3840*x.a*x.b*(μ*x.d)^2- 200*x.a*(μ*x.d)*(μ*x.g)
     - 200*x.b*(μ*x.d)*(μ*x.f)+32/3*(μ*x.f)*(μ*x.g))
      (35/16*x.y 30^3*x.y 29*(μ*x.d)*x.z^3+175/16*x.y 30^3*x.b*(μ*x.d)*x.z^3- 35/48*x.y 30^3*(μ*x.g)*x.z^3
     +497/16*x.y 30^2*x.y 29*x.a*(μ*x.d)*x.z^2- 119/48*x.y 30^2*x.y 29*(μ*x.f)*x.z^2
     - 5/2*x.y 30^2*x.y 27*(μ*x.d)*x.z^3+825*x.y 30^2*x.a*x.b*(μ*x.d)*x.z^2
     - 177/8*x.y 30^2*x.a*(μ*x.g)*x.z^2- 177/8*x.y 30^2*x.b*(μ*x.f)*x.z^2- 1/16*x.y 30^2*(μ*x.e)*x.z^2
     - 7*x.y 30*x.y 29*x.y 28*(μ*x.d)*x.z+49*x.y 30*x.y 29*x.a^2*(μ*x.d)*x.z
     - 35/3*x.y 30*x.y 29*x.a*(μ*x.f)*x.z- 35*x.y 30*x.y 28*x.b*(μ*x.d)*x.z
     +7/3*x.y 30*x.y 28*(μ*x.g)*x.z- 33*x.y 30*x.y 27*x.a*(μ*x.d)*x.z^2
     +8/3*x.y 30*x.y 27*(μ*x.f)*x.z^2- 3060*x.y 30*x.a^2*x.b*(μ*x.d)*x.z+70*x.y 30*x.a^2*(μ*x.g)*x.z
     +130*x.y 30*x.a*x.b*(μ*x.f)*x.z+5/2*x.y 30*x.a*(μ*x.e)*x.z- 35*x.y 29*x.y 28*x.a*(μ*x.d)
     +7/3*x.y 29*x.y 28*(μ*x.f)- 300*x.y 29*x.a^3*(μ*x.d)+20*x.y 29*x.a^2*(μ*x.f)
     +8*x.y 28*x.y 27*(μ*x.d)*x.z- 2640*x.y 28*x.a*x.b*(μ*x.d)+72*x.y 28*x.a*(μ*x.g)
     +72*x.y 28*x.b*(μ*x.f)- 56*x.y 27*x.a^2*(μ*x.d)*x.z+40/3*x.y 27*x.a*(μ*x.f)*x.z
     +40*x.y 26*x.b*(μ*x.d)*x.z- 8/3*x.y 26*(μ*x.g)*x.z+40*x.y 25*x.a*(μ*x.d)- 8/3*x.y 25*(μ*x.f)
     - 8320*x.a^3*x.b*(μ*x.d)- 280/3*x.a^3*(μ*x.g)+1080*x.a^2*x.b*(μ*x.f)) := by
  have y2 : Mark v μ δ I J 2 (Y 30) (x.y 30*x.z) 0 := h.tag 30
  have y3 : Mark v μ δ I J 3 (Y 29) (x.y 29) 0 := h.tag 29
  have w1 := ((s.z13 l h).times h.eight).sub ((y2).mul (h.d1) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((y3).mul (h.c1) h.scale (by decide) (by decide))
  apply (w2).adjust
  · ring
  · ring
  ring

#print axioms Chain.m13

theorem Chain.m9 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 9 (8*Z 2-Y 30*Upper.d2 V W L-Y 29*Upper.c2 V W L) (35/3*x.y 30*x.y 29*(μ*x.d)*x.z- 40/3*x.y 27*(μ*x.d)*x.z+1600*x.a*x.b*(μ*x.d)- 200/3*x.a*(μ*x.g)
     - 200/3*x.b*(μ*x.f))
      (35/24*x.y 30^3*x.y 29*x.z^3+175/48*x.y 30^3*x.b*x.z^3+385/48*x.y 30^2*x.y 29*x.a*x.z^2
     - 5/3*x.y 30^2*x.y 27*x.z^3+175*x.y 30^2*x.a*x.b*x.z^2- 14/3*x.y 30*x.y 29*x.y 28*x.z
     - 35/3*x.y 30*x.y 29*x.a^2*x.z- 35/3*x.y 30*x.y 28*x.b*x.z- 25/3*x.y 30*x.y 27*x.a*x.z^2
     - 700*x.y 30*x.a^2*x.b*x.z- 35/3*x.y 29*x.y 28*x.a- 100*x.y 29*x.a^3+16/3*x.y 28*x.y 27*x.z
     - 560*x.y 28*x.a*x.b+40/3*x.y 27*x.a^2*x.z+40/3*x.y 26*x.b*x.z+40/3*x.y 25*x.a+3200/3*x.a^3*x.b) := by
  have y2 : Mark v μ δ I J 2 (Y 30) (x.y 30*x.z) 0 := h.tag 30
  have y3 : Mark v μ δ I J 3 (Y 29) (x.y 29) 0 := h.tag 29
  have w1 := ((s.z9 l h).times h.eight).sub ((y2).mul (h.d2) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((y3).mul (h.c2) h.scale (by decide) (by decide))
  apply (w2).adjust
  · ring
  · ring
  ring

#print axioms Chain.m9

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}


theorem Chain.mix [CharZero K] {A B C Z : ℕ→K} {a b : Γ}
    (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L)
    (ab : δ*I*J≤a*b) (z : v x.z≤a*b) (u : v x.a≤a) (w : v x.b≤b)
    (f : v (μ*x.f)≤a) (g : v (μ*x.g)≤b) :
    v (μ^3*(8*Z 0-Y 30*Upper.d0 V P-Y 29*Upper.c0 V P))≤a*b ∧
    v (μ^2*(8*Z 1-Y 30*Upper.d1 V W P L-Y 29*Upper.c1 V W L))≤a*b ∧
    v (μ*(8*Z 2-Y 30*Upper.d2 V W L-Y 29*Upper.c2 V W L))≤a*b := by
  have left {k x : K} {M : Γ} (j : v k≤1) (e : v x≤M) : v (k*x)≤M := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le j).trans e
  have right {x k : K} {M : Γ} (e : v x≤M) (j : v k≤1) : v (x*k)≤M := by
    rw [mul_comm]
    exact left j e
  have pair {x y : K} (e : v x≤a) (d : v y≤b) : v (x*y)≤a*b := by
    rw [map_mul]
    exact mul_le_mul e d zero_le zero_le
  have opair {x y : K} (e : v x≤b) (d : v y≤a) : v (x*y)≤a*b := by
    rw [mul_comm]
    exact pair d e
  have div {k j : K} (e : v k=1) (d : v j=1) : v (k/j)≤1 := by
    rw [map_div₀,e,d,div_one]
  have n3 : v 3=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 3 (by decide)
  have n7 : v 7=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 7 (by decide)
  have n8 : v 8=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 8 (by decide)
  have n16 : v 16=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 16 (by decide)
  have n32 : v 32=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 32 (by decide)
  have n35 : v 35=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 35 (by decide)
  have n40 : v 40=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 40 (by decide)
  have n200 : v 200=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 200 (by decide)
  have n272 : v 272=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 272 (by decide)
  have n1600 : v 1600=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 1600 (by decide)
  have n3840 : v 3840=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 3840 (by decide)
  have n4800 : v 4800=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 4800 (by decide)
  have minus : v (-35)=1 := by rw [v.map_neg,n35]
  have d2 : v ((μ*x.d)^2)≤1 := by rw [map_pow];exact pow_le_one₀ zero_le h.d
  have d3 : v ((μ*x.d)^3)≤1 := by rw [map_pow];exact pow_le_one₀ zero_le h.d
  have bound : δ*(I*J)≤a*b := by rwa [←mul_assoc]
  refine ⟨(s.m17 l h).project ?_ bound,(s.m13 l h).project ?_ bound,?_⟩
  · exact v.map_add_le
      (v.map_sub_le
        (v.map_sub_le
          (v.map_add_le
            (v.map_add_le
              (left (left (left (left (div minus n3) (h.target 30)) (h.target 29)) d3) z)
              (left (left (left (div n40 n3) (h.target 27)) d3) z))
            (right (pair (left n4800.le u) w) d3))
          (pair (right (left n272.le u) d2) g))
        (opair (right (left n272.le w) d2) f))
      (pair (left (left n16.le h.d) f) g)
  · exact v.map_add_le
      (v.map_sub_le
        (v.map_sub_le
          (v.map_add_le
            (v.map_sub_le
              (left (left (left (left n7.le (h.target 30)) (h.target 29)) d2) z)
              (left (left (left n8.le (h.target 27)) d2) z))
            (right (pair (left n3840.le u) w) d2))
          (pair (right (left n200.le u) h.d) g))
        (opair (right (left n200.le w) h.d) f))
      (pair (left (div n32 n3) f) g)
  rw [←pow_one μ]
  apply (s.m9 l h).project _ bound
  exact v.map_sub_le
    (v.map_sub_le
      (v.map_add_le
        (v.map_sub_le
          (left (left (left (left (div n35 n3) (h.target 30)) (h.target 29)) h.d) z)
          (left (left (left (div n40 n3) (h.target 27)) h.d) z))
        (right (pair (left n1600.le u) w) h.d))
      (pair (left (div n200 n3) u) g))
    (opair (left (div n200 n3) w) f)

#print axioms Chain.mix
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
