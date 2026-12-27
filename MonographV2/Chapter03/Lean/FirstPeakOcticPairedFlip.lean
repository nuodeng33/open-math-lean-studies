import FirstPeakOcticMatrix

/-! The single polynomial system for both directions, including the independent lower shifts and the triangular correction to the last mixed equation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {K : Type} [Field K]

structure Point (K : Type) where
  x : K
  t : K
  c : K
  v : K
  u : K
  a : K
  f : K
  s : K
  b : K
  g : K
  r : K
  n : K
  P : K
  Q : K
  L : K
  Z : K

def h0 (z : Point K) :=
    -z.n-2*z.Q*z.b-120*z.a*z.b+2*z.f*z.g/3
    -z.n*z.x-z.Q*z.b*z.x-120*z.a*z.b*z.x-z.n*z.x^2/6
    -40*z.L*z.a^3-40*z.P*z.b^3-20*z.a*z.b*z.x^2-20*z.L*z.a^3*z.x
    -20*z.P*z.b^3*z.x

def h1 (z : Point K) :=
    -z.Q*z.v-40*z.a*z.v+z.f*z.u+2*z.f*z.v
    -z.Q*z.v*z.x-60*z.a*z.v*z.x+5*z.f*z.v*z.x-z.s*z.v*z.x
    -60*z.P*z.b^2*z.v+z.P*z.g^2*z.v/3-z.Q*z.v*z.x^2/3-40*z.a*z.v*z.x^2
    +5*z.f*z.v*z.x^2/3-60*z.P*z.b^2*z.v*z.x-8*z.a*z.v*z.x^3-20*z.P*z.b^2*z.v*z.x^2

def h2 (z : Point K) :=
    -40*z.b*z.v+z.g*z.u+2*z.g*z.v-60*z.b*z.v*z.x
    +5*z.g*z.v*z.x-z.r*z.v*z.x-60*z.L*z.a^2*z.v+z.L*z.f^2*z.v/3
    -40*z.b*z.v*z.x^2+5*z.g*z.v*z.x^2/3-60*z.L*z.a^2*z.v*z.x-8*z.b*z.v*z.x^3
    -20*z.L*z.a^2*z.v*z.x^2

def h3 (z : Point K) :=
    -z.n*z.u+5*z.n*z.v/3-z.Q*z.b*z.u+9*z.Q*z.b*z.v
    -2*z.Q*z.g*z.v/3-120*z.a*z.b*z.u+600*z.a*z.b*z.v+3*z.a*z.g*z.u
    -34*z.a*z.g*z.v+3*z.b*z.f*z.u-34*z.b*z.f*z.v+2*z.f*z.g*z.v
    -z.n*z.u*z.x/2-z.n*z.v*z.x+5*z.Q*z.b*z.v*z.x-z.Q*z.g*z.v*z.x/3
    -60*z.a*z.b*z.u*z.x+480*z.a*z.b*z.v*z.x-25*z.a*z.g*z.v*z.x+5*z.a*z.r*z.v*z.x
    -25*z.b*z.f*z.v*z.x+5*z.b*z.s*z.v*z.x+4*z.f*z.g*z.v*z.x/3-5*z.n*z.v*z.x^2/3
    -20*z.L*z.a^3*z.u+380*z.L*z.a^3*z.v-40*z.L*z.a^2*z.f*z.v+z.L*z.a*z.f^2*z.v
    -20*z.P*z.b^3*z.u+380*z.P*z.b^3*z.v-40*z.P*z.b^2*z.g*z.v+z.P*z.b*z.g^2*z.v
    +5*z.Q*z.b*z.v*z.x^2/3+200*z.a*z.b*z.v*z.x^2-25*z.a*z.g*z.v*z.x^2/3-25*z.b*z.f*z.v*z.x^2/3
    -z.n*z.v*z.x^3/3+300*z.L*z.a^3*z.v*z.x-20*z.L*z.a^2*z.f*z.v*z.x+300*z.P*z.b^3*z.v*z.x
    -20*z.P*z.b^2*z.g*z.v*z.x+40*z.a*z.b*z.v*z.x^3+100*z.L*z.a^3*z.v*z.x^2+100*z.P*z.b^3*z.v*z.x^2

def h4 (z : Point K) :=
    -2*z.n/3-14*z.Q*z.b/3+z.Q*z.g/3-240*z.a*z.b
    +40*z.a*z.g/3+40*z.b*z.f/3-2*z.f*z.g/3+z.n*z.t
    -2*z.n*z.x/3+2*z.r*z.s+2*z.Q*z.b*z.t+120*z.a*z.b*z.t
    -80*z.a*z.b*z.x-z.c*z.n*z.x/3-2*z.f*z.g*z.t/3-200*z.L*z.a^3
    +20*z.L*z.a^2*z.f-z.L*z.f^3/27-200*z.P*z.b^3+20*z.P*z.b^2*z.g
    -z.P*z.g^3/27-40*z.a*z.b*z.c*z.x+40*z.L*z.a^3*z.t+40*z.P*z.b^3*z.t

def h5 (z : Point K) :=
    -2*z.Q/3-32*z.a+7*z.f/3+4*z.s
    +z.Q*z.t+40*z.a*z.t+2*z.c*z.s-2*z.f*z.t
    -120*z.P*z.b^2+40*z.P*z.b*z.g/3-z.P*z.g^2/3+z.P*z.r^2
    -z.f*z.t^2+60*z.P*z.b^2*z.t-z.P*z.g^2*z.t/3

def h6 (z : Point K) :=
    -32*z.b+7*z.g/3+4*z.r+40*z.b*z.t
    +2*z.c*z.r-2*z.g*z.t-120*z.L*z.a^2+40*z.L*z.a*z.f/3
    -z.L*z.f^2/3+z.L*z.s^2-z.g*z.t^2+60*z.L*z.a^2*z.t
    -z.L*z.f^2*z.t/3

def h7 (z : Point K) :=
    z.n/3-7*z.Q*z.b+4*z.Q*z.g/9+z.Q*z.r
    -216*z.a*z.b+14*z.a*z.g+32*z.a*z.r+14*z.b*z.f
    +32*z.b*z.s+z.c*z.n-8*z.f*z.g/9-2*z.f*z.r
    -2*z.g*z.s+4*z.n*z.t/3+z.n*z.x/6-4*z.r*z.s
    +2*z.Q*z.b*z.c+2*z.Q*z.g*z.t/3+120*z.a*z.b*z.c+20*z.a*z.b*z.x
    -4*z.a*z.c*z.r+28*z.a*z.g*z.t-4*z.b*z.c*z.s+28*z.b*z.f*z.t
    -2*z.c*z.f*z.g/3+2*z.c*z.n*z.x/3-4*z.f*z.g*z.t-2*z.f*z.r*z.t
    -2*z.g*z.s*z.t+z.n*z.t^2+z.n*z.t*z.x-300*z.L*z.a^3
    +60*z.L*z.a^2*z.s+14*z.L*z.a*z.f^2/3-2*z.L*z.a*z.s^2-2*z.L*z.f^3/9
    -z.L*z.f^2*z.s/3-300*z.P*z.b^3+60*z.P*z.b^2*z.r+14*z.P*z.b*z.g^2/3
    -2*z.P*z.b*z.r^2-2*z.P*z.g^3/9-z.P*z.g^2*z.r/3+z.Q*z.b*z.t^2
    +80*z.a*z.b*z.c*z.x+120*z.a*z.b*z.t^2+120*z.a*z.b*z.t*z.x-6*z.a*z.g*z.t^2
    -6*z.b*z.f*z.t^2+z.n*z.t^2*z.x/2+40*z.L*z.a^3*z.c-80*z.L*z.a^3*z.t
    +40*z.L*z.a^2*z.f*z.t-2*z.L*z.a*z.f^2*z.t+40*z.P*z.b^3*z.c-80*z.P*z.b^3*z.t
    +40*z.P*z.b^2*z.g*z.t-2*z.P*z.b*z.g^2*z.t+60*z.a*z.b*z.t^2*z.x+20*z.L*z.a^3*z.t^2
    +20*z.P*z.b^3*z.t^2

def h8 (z : Point K) :=
    z.Q/3+12*z.a-2*z.f/3-z.s
    +z.Q*z.c+4*z.Q*z.t/3+40*z.a*z.c+56*z.a*z.t
    -2*z.c*z.f-4*z.c*z.s-8*z.f*z.t/3-6*z.s*z.t
    -108*z.P*z.b^2+14*z.P*z.b*z.g+32*z.P*z.b*z.r-4*z.P*z.g^2/9
    -2*z.P*z.g*z.r-2*z.P*z.r^2+z.Q*z.t^2+36*z.a*z.t^2
    -2*z.c*z.f*z.t-6*z.f*z.t^2-3*z.s*z.t^2+60*z.P*z.b^2*z.c
    -4*z.P*z.b*z.c*z.r+28*z.P*z.b*z.g*z.t-z.P*z.c*z.g^2/3-2*z.P*z.g^2*z.t
    -2*z.P*z.g*z.r*z.t-8*z.a*z.t^3+60*z.P*z.b^2*z.t^2-6*z.P*z.b*z.g*z.t^2

def h9 (z : Point K) :=
    12*z.b-2*z.g/3-z.r+40*z.b*z.c
    +56*z.b*z.t-2*z.c*z.g-4*z.c*z.r-8*z.g*z.t/3
    -6*z.r*z.t-108*z.L*z.a^2+14*z.L*z.a*z.f+32*z.L*z.a*z.s
    -4*z.L*z.f^2/9-2*z.L*z.f*z.s-2*z.L*z.s^2+36*z.b*z.t^2
    -2*z.c*z.g*z.t-6*z.g*z.t^2-3*z.r*z.t^2+60*z.L*z.a^2*z.c
    -4*z.L*z.a*z.c*z.s+28*z.L*z.a*z.f*z.t-z.L*z.c*z.f^2/3-2*z.L*z.f^2*z.t
    -2*z.L*z.f*z.s*z.t-8*z.b*z.t^3+60*z.L*z.a^2*z.t^2-6*z.L*z.a*z.f*z.t^2

def h10 (z : Point K) :=
    -z.n/3+4*z.Q*z.b-z.Q*z.g/3-z.Q*z.r/3
    -32*z.Z*z.b+7*z.Z*z.g/3+4*z.Z*z.r+512*z.a*z.b
    -42*z.a*z.g-59*z.a*z.r-42*z.b*z.f-59*z.b*z.s
    -5*z.c*z.n/3+10*z.f*z.g/3+14*z.f*z.r/3+14*z.g*z.s/3
    -10*z.n*z.t/3-z.n*z.x/6+6*z.r*z.s-9*z.Q*z.b*z.c
    -28*z.Q*z.b*z.t+2*z.Q*z.c*z.g/3+2*z.Q*z.c*z.r/3+2*z.Q*z.g*z.t
    +2*z.Q*z.r*z.t+40*z.Z*z.b*z.t+2*z.Z*z.c*z.r-2*z.Z*z.g*z.t
    -600*z.a*z.b*z.c-1984*z.a*z.b*z.t-20*z.a*z.b*z.x+34*z.a*z.c*z.g
    +20*z.a*z.c*z.r+112*z.a*z.g*z.t+102*z.a*z.r*z.t+34*z.b*z.c*z.f
    +20*z.b*z.c*z.s+112*z.b*z.f*z.t+102*z.b*z.s*z.t-2*z.c*z.f*z.g
    -4*z.c*z.f*z.r/3-4*z.c*z.g*z.s/3+2*z.c*z.n*z.t-z.c*z.n*z.x
    -6*z.f*z.g*z.t-6*z.f*z.r*z.t-6*z.g*z.s*z.t+4*z.n*z.t^2
    -7*z.n*z.t*z.x/3-4*z.r*z.s*z.t+1720*z.L*z.a^3-319*z.L*z.a^2*z.f
    -280*z.L*z.a^2*z.s+56*z.L*z.a*z.f^2/3+34*z.L*z.a*z.f*z.s+10*z.L*z.a*z.s^2
    -z.L*z.f^3/3-z.L*z.f^2*z.s-2*z.L*z.f*z.s^2/3+1720*z.P*z.b^3
    -319*z.P*z.b^2*z.g-280*z.P*z.b^2*z.r+56*z.P*z.b*z.g^2/3+34*z.P*z.b*z.g*z.r
    +10*z.P*z.b*z.r^2-z.P*z.g^3/3-z.P*z.g^2*z.r-2*z.P*z.g*z.r^2/3
    +2*z.Q*z.b*z.c*z.t+6*z.Q*z.b*z.t^2-z.Z*z.g*z.t^2+240*z.a*z.b*z.c*z.t
    -120*z.a*z.b*z.c*z.x+696*z.a*z.b*z.t^2-280*z.a*z.b*z.t*z.x-6*z.a*z.c*z.g*z.t
    -18*z.a*z.g*z.t^2-9*z.a*z.r*z.t^2-6*z.b*z.c*z.f*z.t-18*z.b*z.f*z.t^2
    -9*z.b*z.s*z.t^2+2*z.c*z.n*z.t*z.x/3+z.n*z.t^3/3+3*z.n*z.t^2*z.x/2
    -380*z.L*z.a^3*z.c-1960*z.L*z.a^3*z.t+40*z.L*z.a^2*z.c*z.f+10*z.L*z.a^2*z.c*z.s
    +222*z.L*z.a^2*z.f*z.t+120*z.L*z.a^2*z.s*z.t-z.L*z.a*z.c*z.f^2-6*z.L*z.a*z.f^2*z.t
    -6*z.L*z.a*z.f*z.s*z.t-380*z.P*z.b^3*z.c-1960*z.P*z.b^3*z.t+40*z.P*z.b^2*z.c*z.g
    +10*z.P*z.b^2*z.c*z.r+222*z.P*z.b^2*z.g*z.t+120*z.P*z.b^2*z.r*z.t-z.P*z.b*z.c*z.g^2
    -6*z.P*z.b*z.g^2*z.t-6*z.P*z.b*z.g*z.r*z.t+80*z.a*z.b*z.c*z.t*z.x-8*z.a*z.b*z.t^3
    +180*z.a*z.b*z.t^2*z.x+40*z.L*z.a^3*z.c*z.t+240*z.L*z.a^3*z.t^2-9*z.L*z.a^2*z.f*z.t^2
    +40*z.P*z.b^3*z.c*z.t+240*z.P*z.b^3*z.t^2-9*z.P*z.b^2*z.g*z.t^2

structure Zero (z : Point K) : Prop where
  e0 : h0 z=0
  e1 : h1 z=0
  e2 : h2 z=0
  e3 : h3 z=0
  e4 : h4 z=0
  e5 : h5 z=0
  e6 : h6 z=0
  e7 : h7 z=0
  e8 : h8 z=0
  e9 : h9 z=0
  e10 : h10 z=0

#print axioms Point
#print axioms Zero
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired

/-! When the swapped column vanishes the last extra term is a multiple of the sixth row. In the other regime both original columns and that extra term vanish. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {K : Type} [Field K]

variable [CharZero K] {z : Point K}
theorem direct (h : Zero z) (l : z.L=0) :
    Matrix z.x z.t z.c z.v z.u z.a z.f z.s z.b z.g z.r z.n z.P z.Q := by
  constructor
  · have k := h.e0
    unfold h0 at k
    rw [l] at k
    linear_combination k
  · have k := h.e1
    unfold h1 at k
    linear_combination k
  · have k := h.e2
    unfold h2 at k
    rw [l] at k
    linear_combination k
  · have k := h.e3
    unfold h3 at k
    rw [l] at k
    linear_combination k
  · have k := h.e4
    unfold h4 at k
    rw [l] at k
    linear_combination k
  · have k := h.e5
    unfold h5 at k
    linear_combination k
  · have k := h.e6
    unfold h6 at k
    rw [l] at k
    linear_combination k
  · have k := h.e7
    unfold h7 at k
    rw [l] at k
    linear_combination k
  · have k := h.e8
    unfold h8 at k
    linear_combination k
  · have k := h.e9
    unfold h9 at k
    rw [l] at k
    linear_combination k
  · have k := h.e10
    unfold h10 at k
    rw [l] at k
    have j := h.e6
    unfold h6 at j
    rw [l] at j
    linear_combination k-z.Z*j

theorem reflected (h : Zero z) (p : z.P=0) (q : z.Q=0) (d : z.Z=0) :
    Matrix z.x z.t z.c z.v z.u z.b z.g z.r z.a z.f z.s z.n z.L 0 := by
  constructor
  · have k := h.e0
    unfold h0 at k
    rw [p,q] at k
    linear_combination k
  · have k := h.e2
    unfold h2 at k
    linear_combination k
  · have k := h.e1
    unfold h1 at k
    rw [p,q] at k
    linear_combination k
  · have k := h.e3
    unfold h3 at k
    rw [p,q] at k
    linear_combination k
  · have k := h.e4
    unfold h4 at k
    rw [p,q] at k
    linear_combination k
  · have k := h.e6
    unfold h6 at k
    linear_combination k
  · have k := h.e5
    unfold h5 at k
    rw [p,q] at k
    linear_combination k
  · have k := h.e7
    unfold h7 at k
    rw [p,q] at k
    linear_combination k
  · have k := h.e9
    unfold h9 at k
    linear_combination k
  · have k := h.e8
    unfold h8 at k
    rw [p,q] at k
    linear_combination k
  · have k := h.e10
    unfold h10 at k
    rw [p,q,d] at k
    linear_combination k

#print axioms direct
#print axioms reflected
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
