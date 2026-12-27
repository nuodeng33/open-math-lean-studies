import SecondPoleLinkPeakExtraFinalRow
import SecondPoleLinkPeakExtraFinalBounds
import Mathlib.Tactic.FieldSimp
import SecondPoleLinkPeakExtraLeadS31
import SecondPoleLinkPeakExtraLeadD31
import SecondPoleLinkPeakExtraLeadC35

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 19000
variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [CommRing R]

structure Data (K R : Type) [Field K] [CommRing R] where
  μ : K
  A : K
  B : K
  t : K
  c : K
  s : K
  r : K
  n : K
  j : K
  x : Upper.Raw K
  p : R
  q : R
  a : R
  b : R
  f : R
  g : R
  S : R
  D : R
  P : R
  Q : R
  E : R
  N : R
  J : R

structure Valid (v : Valuation K Γ) (i : R→+*K) (d : Data K R) : Prop where
  inside : ∀ a, v (i a)≤1
  mn : d.μ≠0
  an : d.A≠0
  bn : d.B≠0
  tn : d.t≠0
  cn : d.c≠0
  bounds : Upper.Bounds v d.μ (v d.A) (v d.B) d.x
  p : i d.p=d.t/d.c/d.μ
  q : i d.q=d.c/d.t^2/d.μ
  a : i d.a=d.x.a/d.A
  b : i d.b=d.x.b/d.B
  f : i d.f=d.μ*d.x.f/d.A
  g : i d.g=d.μ*d.x.g/d.B
  s : i d.S=d.μ*(d.c/d.t^2)*d.s/d.A
  r : i d.D=d.μ*(d.c/d.t^2)*d.r/d.B
  P : i d.P=d.μ*(-d.x.y 29/8)*d.A^2/d.B
  Q : i d.Q=d.μ*(d.x.y 25-7*d.x.y 29*d.x.y 28/8)/d.B
  e : i d.E=d.μ*(3*d.x.e)/d.A/d.B
  n : i d.N=d.n/d.A/d.B
  j : i d.J=d.μ*d.j/(d.A*d.B)

variable {v : Valuation K Γ} {i : R→+*K} {d : Data K R}
    {Y T V W P L O : ℕ→K}

theorem Valid.tiny (h : Valid v i d) (a : R) {k : K} (b : v k<1) :
    v (i a*k)<1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le (h.inside a)).trans_lt b

theorem Valid.tinyA (h : Valid v i d) (a : R) {k : K} (b : v k<v d.A) :
    v (i a*(k/d.A))<1 := by
  apply h.tiny
  rwa [map_div₀,div_lt_one₀ h.bounds.posA]

theorem Valid.tinyB (h : Valid v i d) (a : R) {k : K} (b : v k<v d.B) :
    v (i a*(k/d.B))<1 := by
  apply h.tiny
  rwa [map_div₀,div_lt_one₀ h.bounds.posB]

theorem Valid.tinyAB (h : Valid v i d) (a : R) {k : K} (b : v k<v d.A*v d.B) :
    v (i a*(k/(d.A*d.B)))<1 := by
  apply h.tiny
  rw [map_div₀,map_mul v d.A d.B,div_lt_one₀ (mul_pos h.bounds.posA h.bounds.posB)]
  exact b

def equation6 (d : Data K R) : R := -8*d.a-3*d.p*d.S-2*d.q*d.f
def equation5 (d : Data K R) : R :=
  3*(-8*d.b-3*d.p*d.D-2*d.q*d.g)+
  d.P*(-18*d.a*d.f*d.p*d.q-12*d.a*d.S*d.p*d.q-
    d.f^2*d.p*d.q^2-6*d.f*d.S*d.p^2*d.q)
def equation3 (d : Data K R) : R :=
  -24*d.a*d.b+d.N-27*d.p*(d.b*d.S+d.a*d.D)-12*d.p^2*d.S*d.D+
  d.q*(2*d.E-18*(d.b*d.f+d.a*d.g)-6*d.J)-4*d.p*d.q*(d.g*d.S+d.f*d.D)+
  2*d.p*d.q*d.Q*d.S+d.P*(-27*d.a^2*d.f*d.p*d.q+30*d.a^2*d.p*d.q*d.S-
    3*d.a*d.p*d.q^2*d.f^2-18*d.a*d.p^2*d.q*d.f*d.S-2*d.p^3*d.q*d.f*d.S^2)

theorem six_tiny [CharZero K] (h : Valid v i d) (k : Upper.Source d.x Y T V W P L)
    (b : Slice6 v d.μ (v d.A) (v d.B) d.x T V W P L O)
    (e : row6 T V W P L O d.t d.c d.s=0) : v (i (equation6 d))<1 := by
  have m : termB6 V W= -8*d.x.a := by
    rw [termB6,k.solveV2,k.solveW2]
    ring
  have l : termL6 L=d.x.f := k.l6
  unfold row6 at e
  rw [m,l] at e
  have g : v (d.μ^2*termG6 V W L*d.A)<1 := by rw [map_mul];exact b.errG6
  have z := v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
      (v.map_add_lt (v.map_add_lt (v.map_add_lt
        (h.tinyA (-d.p^3*d.q^3) b.errO6)
        (h.tinyA (-d.p^2*d.q^2) b.errT6))
        (h.tinyA (-d.p*d.q) b.errD6))
        (h.tinyA (-d.p*d.q^2) b.errC6))
        (h.tiny (-d.p^3*d.q^2*d.S) b.errU6))
        (h.tiny (-d.p^2*d.q*d.S) b.errS6))
        (h.tiny (-2*d.p*d.q*d.S) b.errM6))
        (h.tiny (-d.p^3*d.q*d.S^2) g)
  have mn := h.mn
  have an := h.an
  have tn := h.tn
  have cn := h.cn
  convert z using 2
  unfold equation6
  simp only [map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,h.p,h.q,h.a,h.f,h.s]
  linear_combination (norm := (field_simp;ring)) e/(d.t^3*d.A)

#print axioms Data
#print axioms Valid
#print axioms Valid.tiny
#print axioms Valid.tinyA
#print axioms Valid.tinyB
#print axioms Valid.tinyAB
#print axioms equation6
#print axioms equation5
#print axioms equation3
#print axioms six_tiny
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 19000
variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [CommRing R]
variable [CharZero K]
variable {v : Valuation K Γ} {i : R→+*K} {d : Data K R}
    {Y T V W P L O : ℕ→K}

theorem five_tiny (h : Valid v i d) (k : Upper.Source d.x Y T V W P L)
    (b : Slice5 v d.μ (v d.A) (v d.B) d.x T V W P L O)
    (e : row5 T V W P L O d.t d.c d.s d.r=0) : v (i (equation5 d))<1 := by
  have m : termB5 V W= -8*d.x.b := by
    rw [termB5,k.solveV3,k.solveW3]
    ring
  have l : termL5 L=d.x.g := k.l7
  unfold row5 at e
  rw [m,l] at e
  have g5 : v (d.μ^2*termG5 V W L*d.A^2)<v d.B := by
    rw [map_mul,map_pow]
    exact b.errG5
  have z5 : v (d.μ^2*termZ5 V*d.A)<1 := by rw [map_mul];exact b.errZ5
  have u : v (d.μ^4*termU5 V P*d.A)<v d.B := by rw [map_mul];exact b.errU5
  have s5 : v (d.μ^2*(termS5 V P L-1/4*d.x.y 29*d.x.f)*d.A)<v d.B := by
    rw [map_mul]
    exact b.errS5
  have d5 : v (d.μ^2*(termD5 V W P L-3/4*d.x.y 29*d.x.a*d.x.f))<v d.B :=
    h.bounds.decays_D5 k
  have m5 : v (d.μ^1*(d.A*(termM5 V-1/4*d.x.y 29*d.x.a)))<v d.B :=
    h.bounds.decays_M5 d.A rfl k
  have h₀ := v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (h.tinyB (-3*d.p^3*d.q^3) b.errO5)
    (h.tinyB (-3*d.p^2*d.q^2) b.errT5))
    (h.tinyB (-3*d.p*d.q) d5))
    (h.tinyB (-3*d.p*d.q^2) b.errC5))
    (h.tinyB (-3*d.p^3*d.q^2*d.S) u))
    (h.tiny (-3*d.p^3*d.q^2*d.D) b.errV5))
    (h.tinyB (-3*d.p^2*d.q*d.S) s5))
    (h.tiny (-3*d.p^2*d.q*d.D) b.errR5))
    (h.tinyB (-6*d.p*d.q*d.S) m5))
    (h.tiny (-6*d.p*d.q*d.D) b.errN5))
    (h.tiny (-6*d.p^3*d.q*d.S*d.D) z5))
    (h.tinyB (-3*d.p^3*d.q*d.S^2) g5)
  have mn := h.mn
  have an := h.an
  have bn := h.bn
  have tn := h.tn
  have cn := h.cn
  convert h₀ using 2
  unfold equation5
  simp only [map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,
    h.p,h.q,h.a,h.b,h.f,h.g,h.s,h.r,h.P]
  linear_combination (norm := (field_simp;ring)) 3*e/(d.t^3*d.B)

#print axioms five_tiny
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 19000
variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [CommRing R]
variable [CharZero K]
variable {v : Valuation K Γ} {i : R→+*K} {d : Data K R}
    {Y T V W P L O : ℕ→K}

theorem three_tiny (h : Valid v i d) (k : Upper.Source d.x Y T V W P L)
    (b : Slice3 v d.μ (v d.A) (v d.B) d.x T V W P L O)
    (e : row3 T V W P L O d.t d.c d.s d.r=0)
    (n : d.n=d.x.z*(d.x.y 27-7*d.x.y 30*d.x.y 29/8))
    (j : 2*L 3+P 11-2*W 1*L 6-2*W 2*L 5=2*d.j) : v (i (equation3 d))<1 := by
  have m : termB3 V W= -8*d.x.a*d.x.b+d.n/3 := by
    rw [termB3,k.solveV2,k.solveV3,k.solveW2,k.solveW3,k.solveV5,n]
    ring
  have l : termL3 V W L=d.j-d.x.e/2+3*(d.x.b*d.x.f+d.x.a*d.x.g) := by
    rw [termL3,k.solveV2,k.solveV3,k.solveW2,k.solveW3,k.l6,k.l7]
    rw [k.solveW2,k.solveW3,k.l6,k.l7,k.p9] at j
    linear_combination j/2
  have z : W 1-(3*V 5+2*W 1)/8=3*d.x.b := by
    rw [k.solveW3,k.solveV3]
    ring
  have u : W 2-(3*V 6+2*W 2)/8=3*d.x.a := by
    rw [k.solveW2,k.solveV2]
    ring
  unfold row3 at e
  rw [m,l,z,u,k.p9] at e
  have d3 : v (d.μ^2*(termD3 V W P L-9/8*d.x.y 29*d.x.a^2*d.x.f))<v d.A*v d.B :=
    h.bounds.decays_D3 k
  have c3 : v (d.μ^3*(termC3 V W P-1/8*d.x.y 29*d.x.a*d.x.f^2))<v d.A*v d.B :=
    h.bounds.decays_C3 k
  have s3 : v (d.μ^2*(termS3 V W P L-3/4*d.x.y 29*d.x.a*d.x.f))<v d.B :=
    h.bounds.decays_S3 k
  have m3 : v (d.μ^1*(termM3 V W-(-7/24*d.x.y 29*d.x.y 28-
      5/8*d.x.y 29*d.x.a^2+1/3*d.x.y 25-2/3*d.x.g)))<v d.B :=
    h.bounds.decays_M3 k
  have n3 : v (d.μ^1*(termN3 V W-(-2/3*d.x.f)))<v d.A :=
    h.bounds.decays_N3 k
  have g3 : v (d.μ^2*(d.A*(termG3 V W P L-1/12*d.x.y 29*d.x.f)))<v d.B :=
    h.bounds.decays_G3 d.A rfl k
  have h₀ := v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (h.tinyAB (-3*d.p^3*d.q^3) b.errO3)
    (h.tinyAB (-3*d.p^2*d.q^2) b.errT3))
    (h.tinyAB (-3*d.p*d.q) d3))
    (h.tinyAB (-3*d.p*d.q^2) c3))
    (h.tinyB (-3*d.p^3*d.q^2*d.S) b.errU3))
    (h.tinyA (-3*d.p^3*d.q^2*d.D) b.errV3))
    (h.tinyB (-3*d.p^2*d.q*d.S) s3))
    (h.tinyA (-3*d.p^2*d.q*d.D) b.errR3))
    (h.tinyB (-6*d.p*d.q*d.S) m3))
    (h.tinyA (-6*d.p*d.q*d.D) n3))
    (h.tiny (-6*d.p^3*d.q*d.S*d.D) b.errZ3))
    (h.tinyB (-3*d.p^3*d.q*d.S^2) g3)
  have mn := h.mn
  have an := h.an
  have bn := h.bn
  have tn := h.tn
  have cn := h.cn
  convert h₀ using 2
  unfold equation3
  simp only [map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,
    h.p,h.q,h.a,h.b,h.f,h.g,h.s,h.r,h.P,h.Q,h.e,h.n,h.j]
  linear_combination (norm := (field_simp;ring)) 3*e/(d.t^3*d.A*d.B)

#print axioms three_tiny
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
