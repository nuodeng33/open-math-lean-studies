import FirstPeakOcticPairedFlip
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Valuation.Basic

/-! The two scale factors act on the homogeneous auxiliary columns with opposite ratios. The degree-30 correction acts with the same weight as the even direction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {K : Type} [Field K]

def expand (z : Point K) (A B P L : K) : Point K :=
  ⟨z.x,z.t,z.c,z.v,z.u,A*z.a,A*z.f,A*z.s,B*z.b,B*z.g,B*z.r,
    A*B*z.n,P,A*z.Q,L,A*z.Z⟩

def normalized (q : Point K) (A B : K) : Point K :=
  ⟨q.x,q.t,q.c,q.v,q.u,q.a/A,q.f/A,q.s/A,q.b/B,q.g/B,q.r/B,
    q.n/(A*B),B^2*q.P/A,q.Q/A,A^2*q.L/B,q.Z/A⟩

variable {A B : K}

theorem recover (q : Point K) (a : A≠0) (b : B≠0) :
    expand (normalized q A B) A B q.P q.L=q := by
  simp only [expand,normalized,mul_div_cancel₀ _ a,mul_div_cancel₀ _ b,
    mul_div_cancel₀ _ (mul_ne_zero a b)]

theorem ratios (q : Point K) (a : A≠0) (b : B≠0) :
    B^2*q.P=A*(normalized q A B).P ∧ A^2*q.L=B*(normalized q A B).L := by
  exact ⟨(mul_div_cancel₀ _ a).symm,(mul_div_cancel₀ _ b).symm⟩

theorem multiply0 (z : Point K) (P L : K) (pa : B^2*P=A*z.P) (la : A^2*L=B*z.L) :
    h0 (expand z A B P L)=A*B*h0 z := by
  simp only [h0,expand]
  linear_combination (B*(-40*z.b^3-20*z.b^3*z.x))*pa +
    (A*(-40*z.a^3-20*z.a^3*z.x))*la

theorem restore0 (q : Point K) (a : A≠0) (b : B≠0) :
    h0 q=A*B*h0 (normalized q A B) := by
  have pl := ratios q a b
  have d := multiply0 (normalized q A B) q.P q.L pl.1 pl.2
  rwa [recover q a b] at d

theorem multiply1 (z : Point K) (P L : K) (pa : B^2*P=A*z.P) :
    h1 (expand z A B P L)=A*h1 z := by
  simp only [h1,expand]
  linear_combination ((-60*z.b^2*z.v+z.g^2*z.v/3-60*z.b^2*z.v*z.x-20*z.b^2*z.v*z.x^2))*pa

theorem restore1 (q : Point K) (a : A≠0) (b : B≠0) :
    h1 q=A*h1 (normalized q A B) := by
  have pl := ratios q a b
  have d := multiply1 (normalized q A B) q.P q.L pl.1
  rwa [recover q a b] at d

theorem multiply2 (z : Point K) (P L : K) (la : A^2*L=B*z.L) :
    h2 (expand z A B P L)=B*h2 z := by
  simp only [h2,expand]
  linear_combination ((-60*z.a^2*z.v+z.f^2*z.v/3-60*z.a^2*z.v*z.x-20*z.a^2*z.v*z.x^2))*la

theorem restore2 (q : Point K) (a : A≠0) (b : B≠0) :
    h2 q=B*h2 (normalized q A B) := by
  have pl := ratios q a b
  have d := multiply2 (normalized q A B) q.P q.L pl.2
  rwa [recover q a b] at d

theorem multiply3 (z : Point K) (P L : K) (pa : B^2*P=A*z.P) (la : A^2*L=B*z.L) :
    h3 (expand z A B P L)=A*B*h3 z := by
  simp only [h3,expand]
  linear_combination (B*(-20*z.b^3*z.u+380*z.b^3*z.v-40*z.b^2*z.g*z.v+z.b*z.g^2*z.v
    +300*z.b^3*z.v*z.x-20*z.b^2*z.g*z.v*z.x+100*z.b^3*z.v*z.x^2))*pa +
    (A*(-20*z.a^3*z.u+380*z.a^3*z.v-40*z.a^2*z.f*z.v+z.a*z.f^2*z.v
    +300*z.a^3*z.v*z.x-20*z.a^2*z.f*z.v*z.x+100*z.a^3*z.v*z.x^2))*la

theorem restore3 (q : Point K) (a : A≠0) (b : B≠0) :
    h3 q=A*B*h3 (normalized q A B) := by
  have pl := ratios q a b
  have d := multiply3 (normalized q A B) q.P q.L pl.1 pl.2
  rwa [recover q a b] at d

theorem multiply4 (z : Point K) (P L : K) (pa : B^2*P=A*z.P) (la : A^2*L=B*z.L) :
    h4 (expand z A B P L)=A*B*h4 z := by
  simp only [h4,expand]
  linear_combination (B*(-200*z.b^3+20*z.b^2*z.g-z.g^3/27+40*z.b^3*z.t))*pa +
    (A*(-200*z.a^3+20*z.a^2*z.f-z.f^3/27+40*z.a^3*z.t))*la

theorem restore4 (q : Point K) (a : A≠0) (b : B≠0) :
    h4 q=A*B*h4 (normalized q A B) := by
  have pl := ratios q a b
  have d := multiply4 (normalized q A B) q.P q.L pl.1 pl.2
  rwa [recover q a b] at d

theorem multiply5 (z : Point K) (P L : K) (pa : B^2*P=A*z.P) :
    h5 (expand z A B P L)=A*h5 z := by
  simp only [h5,expand]
  linear_combination ((-120*z.b^2+40*z.b*z.g/3-z.g^2/3+z.r^2
    +60*z.b^2*z.t-z.g^2*z.t/3))*pa

theorem restore5 (q : Point K) (a : A≠0) (b : B≠0) :
    h5 q=A*h5 (normalized q A B) := by
  have pl := ratios q a b
  have d := multiply5 (normalized q A B) q.P q.L pl.1
  rwa [recover q a b] at d

theorem multiply6 (z : Point K) (P L : K) (la : A^2*L=B*z.L) :
    h6 (expand z A B P L)=B*h6 z := by
  simp only [h6,expand]
  linear_combination ((-120*z.a^2+40*z.a*z.f/3-z.f^2/3+z.s^2
    +60*z.a^2*z.t-z.f^2*z.t/3))*la

theorem restore6 (q : Point K) (a : A≠0) (b : B≠0) :
    h6 q=B*h6 (normalized q A B) := by
  have pl := ratios q a b
  have d := multiply6 (normalized q A B) q.P q.L pl.2
  rwa [recover q a b] at d

theorem multiply7 (z : Point K) (P L : K) (pa : B^2*P=A*z.P) (la : A^2*L=B*z.L) :
    h7 (expand z A B P L)=A*B*h7 z := by
  simp only [h7,expand]
  linear_combination (B*(-300*z.b^3+60*z.b^2*z.r+14*z.b*z.g^2/3-2*z.b*z.r^2
    -2*z.g^3/9-z.g^2*z.r/3+40*z.b^3*z.c-80*z.b^3*z.t
    +40*z.b^2*z.g*z.t-2*z.b*z.g^2*z.t+20*z.b^3*z.t^2))*pa +
    (A*(-300*z.a^3+60*z.a^2*z.s+14*z.a*z.f^2/3-2*z.a*z.s^2
    -2*z.f^3/9-z.f^2*z.s/3+40*z.a^3*z.c-80*z.a^3*z.t
    +40*z.a^2*z.f*z.t-2*z.a*z.f^2*z.t+20*z.a^3*z.t^2))*la

theorem restore7 (q : Point K) (a : A≠0) (b : B≠0) :
    h7 q=A*B*h7 (normalized q A B) := by
  have pl := ratios q a b
  have d := multiply7 (normalized q A B) q.P q.L pl.1 pl.2
  rwa [recover q a b] at d

theorem multiply8 (z : Point K) (P L : K) (pa : B^2*P=A*z.P) :
    h8 (expand z A B P L)=A*h8 z := by
  simp only [h8,expand]
  linear_combination ((-108*z.b^2+14*z.b*z.g+32*z.b*z.r-4*z.g^2/9
    -2*z.g*z.r-2*z.r^2+60*z.b^2*z.c-4*z.b*z.c*z.r
    +28*z.b*z.g*z.t-z.c*z.g^2/3-2*z.g^2*z.t-2*z.g*z.r*z.t
    +60*z.b^2*z.t^2-6*z.b*z.g*z.t^2))*pa

theorem restore8 (q : Point K) (a : A≠0) (b : B≠0) :
    h8 q=A*h8 (normalized q A B) := by
  have pl := ratios q a b
  have d := multiply8 (normalized q A B) q.P q.L pl.1
  rwa [recover q a b] at d

theorem multiply9 (z : Point K) (P L : K) (la : A^2*L=B*z.L) :
    h9 (expand z A B P L)=B*h9 z := by
  simp only [h9,expand]
  linear_combination ((-108*z.a^2+14*z.a*z.f+32*z.a*z.s-4*z.f^2/9
    -2*z.f*z.s-2*z.s^2+60*z.a^2*z.c-4*z.a*z.c*z.s
    +28*z.a*z.f*z.t-z.c*z.f^2/3-2*z.f^2*z.t-2*z.f*z.s*z.t
    +60*z.a^2*z.t^2-6*z.a*z.f*z.t^2))*la

theorem restore9 (q : Point K) (a : A≠0) (b : B≠0) :
    h9 q=B*h9 (normalized q A B) := by
  have pl := ratios q a b
  have d := multiply9 (normalized q A B) q.P q.L pl.2
  rwa [recover q a b] at d

theorem multiply10 (z : Point K) (P L : K) (pa : B^2*P=A*z.P) (la : A^2*L=B*z.L) :
    h10 (expand z A B P L)=A*B*h10 z := by
  simp only [h10,expand]
  linear_combination (B*(1720*z.b^3-319*z.b^2*z.g-280*z.b^2*z.r+56*z.b*z.g^2/3
    +34*z.b*z.g*z.r+10*z.b*z.r^2-z.g^3/3-z.g^2*z.r
    -2*z.g*z.r^2/3-380*z.b^3*z.c-1960*z.b^3*z.t+40*z.b^2*z.c*z.g
    +10*z.b^2*z.c*z.r+222*z.b^2*z.g*z.t+120*z.b^2*z.r*z.t-z.b*z.c*z.g^2
    -6*z.b*z.g^2*z.t-6*z.b*z.g*z.r*z.t+40*z.b^3*z.c*z.t+240*z.b^3*z.t^2
    -9*z.b^2*z.g*z.t^2))*pa +
    (A*(1720*z.a^3-319*z.a^2*z.f-280*z.a^2*z.s+56*z.a*z.f^2/3
    +34*z.a*z.f*z.s+10*z.a*z.s^2-z.f^3/3-z.f^2*z.s
    -2*z.f*z.s^2/3-380*z.a^3*z.c-1960*z.a^3*z.t+40*z.a^2*z.c*z.f
    +10*z.a^2*z.c*z.s+222*z.a^2*z.f*z.t+120*z.a^2*z.s*z.t-z.a*z.c*z.f^2
    -6*z.a*z.f^2*z.t-6*z.a*z.f*z.s*z.t+40*z.a^3*z.c*z.t+240*z.a^3*z.t^2
    -9*z.a^2*z.f*z.t^2))*la

theorem restore10 (q : Point K) (a : A≠0) (b : B≠0) :
    h10 q=A*B*h10 (normalized q A B) := by
  have pl := ratios q a b
  have d := multiply10 (normalized q A B) q.P q.L pl.1 pl.2
  rwa [recover q a b] at d

#print axioms recover
#print axioms ratios
#print axioms restore0
#print axioms restore1
#print axioms restore2
#print axioms restore3
#print axioms restore4
#print axioms restore5
#print axioms restore6
#print axioms restore7
#print axioms restore8
#print axioms restore9
#print axioms restore10
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired

/-! Directional rescaling preserves all strict errors, including the three rows involving the affine quotient coordinate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Paired

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

structure Near (z : Point K) (u b : Γ) : Prop where
  e0 : v (h0 z)<u*b
  e1 : v (h1 z)<u
  e2 : v (h2 z)<b
  e3 : v (h3 z)<u*b
  e4 : v (h4 z)<u*b
  e5 : v (h5 z)<u
  e6 : v (h6 z)<b
  e7 : v (h7 z)<u*b
  e8 : v (h8 z)<u
  e9 : v (h9 z)<b
  e10 : v (h10 z)<u*b

omit [CharZero K] in
theorem strict_scale {m y : K} (p : m≠0) (h : v (m*y)<v m) : v y<1 := by
  rw [map_mul] at h
  by_contra e
  exact h.not_ge (le_mul_of_one_le_right (v.pos_iff.mpr p).le (not_lt.mp e))

omit [CharZero K] in
theorem reduced {z : Point K} {A B : K} (ha : A≠0) (hb : B≠0)
    (y : Near v z (v A) (v B)) : Near v (normalized z A B) 1 1 := by
  constructor
  · have q := y.e0
    rw [restore0 z ha hb,←map_mul] at q
    rw [one_mul]
    exact strict_scale v (mul_ne_zero ha hb) q
  · have q := y.e1
    rw [restore1 z ha hb] at q
    exact strict_scale v ha q
  · have q := y.e2
    rw [restore2 z ha hb] at q
    exact strict_scale v hb q
  · have q := y.e3
    rw [restore3 z ha hb,←map_mul] at q
    rw [one_mul]
    exact strict_scale v (mul_ne_zero ha hb) q
  · have q := y.e4
    rw [restore4 z ha hb,←map_mul] at q
    rw [one_mul]
    exact strict_scale v (mul_ne_zero ha hb) q
  · have q := y.e5
    rw [restore5 z ha hb] at q
    exact strict_scale v ha q
  · have q := y.e6
    rw [restore6 z ha hb] at q
    exact strict_scale v hb q
  · have q := y.e7
    rw [restore7 z ha hb,←map_mul] at q
    rw [one_mul]
    exact strict_scale v (mul_ne_zero ha hb) q
  · have q := y.e8
    rw [restore8 z ha hb] at q
    exact strict_scale v ha q
  · have q := y.e9
    rw [restore9 z ha hb] at q
    exact strict_scale v hb q
  · have q := y.e10
    rw [restore10 z ha hb,←map_mul] at q
    rw [one_mul]
    exact strict_scale v (mul_ne_zero ha hb) q

#print axioms strict_scale
#print axioms reduced
end Paired
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

/-! A pair of affine samples determines the homogeneous value of each quotient row. The low rows require only the sample at zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Paired

def fixed (z : Point K) (j : K) : Point K := {z with v:=1,u:=j}
def dual (z : Point K) (j : K) : Point K := {z with v:=j,u:=1}

omit [CharZero K] in
theorem dual_normalized (z : Point K) (j A B : K) :
    normalized (dual z j) A B=dual (normalized z A B) j := rfl

omit [CharZero K] in
theorem interpolate1 (z : Point K) (j : K) :
    h1 (dual z j)=h1 (fixed z 1)+(j-1)*h1 (fixed z 0) := by
  simp only [h1,dual,fixed]
  ring

omit [CharZero K] in
theorem interpolate2 (z : Point K) (j : K) :
    h2 (dual z j)=h2 (fixed z 1)+(j-1)*h2 (fixed z 0) := by
  simp only [h2,dual,fixed]
  ring

omit [CharZero K] in
theorem interpolate3 (z : Point K) (j : K) :
    h3 (dual z j)=h3 (fixed z 1)+(j-1)*h3 (fixed z 0) := by
  simp only [h3,dual,fixed]
  ring

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
omit [CharZero K] in
theorem interpolate {p q m n j : K} {b : Γ}
    (ij : v j≤1) (e : q+(j-1)*p=0) (h : v (p-m)<b) (l : v (q-n)<b) :
    v (n+(j-1)*m)<b := by
  have u : v (j-1)≤1 := v.map_sub_le ij (map_one _).le
  have k := v.map_add_lt l
    (show v ((j-1)*(p-m))<b by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le u).trans_lt h)
  rw [show q-n+(j-1)*(p-m)= -(n+(j-1)*m) by linear_combination e,v.map_neg] at k
  exact k

#print axioms dual_normalized
#print axioms interpolate1
#print axioms interpolate2
#print axioms interpolate3
#print axioms interpolate
end Paired
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
