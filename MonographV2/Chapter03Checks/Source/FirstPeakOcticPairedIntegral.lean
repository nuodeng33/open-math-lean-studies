import FirstPeakOcticPairedFlip
import Mathlib.Tactic.Ring

/-! Integer representatives of the eleven rows before reducing through a residue homomorphism. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {K : Type} [Field K]

variable {A : Type} [CommRing A]
def move (φ : A →+* K) (z : Point A) : Point K :=
  ⟨φ z.x,φ z.t,φ z.c,φ z.v,φ z.u,φ z.a,φ z.f,φ z.s,φ z.b,φ z.g,φ z.r,φ z.n,φ z.P,φ z.Q,φ z.L,φ z.Z⟩

def rep0 (z : Point A) :=
    -54*z.n-108*z.Q*z.b-6480*z.a*z.b+36*z.f*z.g
    -54*z.n*z.x-54*z.Q*z.b*z.x-6480*z.a*z.b*z.x-9*z.n*z.x^2
    -2160*z.L*z.a^3-2160*z.P*z.b^3-1080*z.a*z.b*z.x^2-1080*z.L*z.a^3*z.x
    -1080*z.P*z.b^3*z.x

theorem link0 [CharZero K] (φ : A →+* K) (z : Point A) :
    φ (rep0 z)=54*h0 (move φ z) := by
  simp [rep0,h0,move,map_ofNat]
  ring

def rep1 (z : Point A) :=
    -54*z.Q*z.v-2160*z.a*z.v+54*z.f*z.u+108*z.f*z.v
    -54*z.Q*z.v*z.x-3240*z.a*z.v*z.x+270*z.f*z.v*z.x-54*z.s*z.v*z.x
    -3240*z.P*z.b^2*z.v+18*z.P*z.g^2*z.v-18*z.Q*z.v*z.x^2-2160*z.a*z.v*z.x^2
    +90*z.f*z.v*z.x^2-3240*z.P*z.b^2*z.v*z.x-432*z.a*z.v*z.x^3-1080*z.P*z.b^2*z.v*z.x^2

theorem link1 [CharZero K] (φ : A →+* K) (z : Point A) :
    φ (rep1 z)=54*h1 (move φ z) := by
  simp [rep1,h1,move,map_ofNat]
  ring

def rep2 (z : Point A) :=
    -2160*z.b*z.v+54*z.g*z.u+108*z.g*z.v-3240*z.b*z.v*z.x
    +270*z.g*z.v*z.x-54*z.r*z.v*z.x-3240*z.L*z.a^2*z.v+18*z.L*z.f^2*z.v
    -2160*z.b*z.v*z.x^2+90*z.g*z.v*z.x^2-3240*z.L*z.a^2*z.v*z.x-432*z.b*z.v*z.x^3
    -1080*z.L*z.a^2*z.v*z.x^2

theorem link2 [CharZero K] (φ : A →+* K) (z : Point A) :
    φ (rep2 z)=54*h2 (move φ z) := by
  simp [rep2,h2,move,map_ofNat]
  ring

def rep3 (z : Point A) :=
    -54*z.n*z.u+90*z.n*z.v-54*z.Q*z.b*z.u+486*z.Q*z.b*z.v
    -36*z.Q*z.g*z.v-6480*z.a*z.b*z.u+32400*z.a*z.b*z.v+162*z.a*z.g*z.u
    -1836*z.a*z.g*z.v+162*z.b*z.f*z.u-1836*z.b*z.f*z.v+108*z.f*z.g*z.v
    -27*z.n*z.u*z.x-54*z.n*z.v*z.x+270*z.Q*z.b*z.v*z.x-18*z.Q*z.g*z.v*z.x
    -3240*z.a*z.b*z.u*z.x+25920*z.a*z.b*z.v*z.x-1350*z.a*z.g*z.v*z.x+270*z.a*z.r*z.v*z.x
    -1350*z.b*z.f*z.v*z.x+270*z.b*z.s*z.v*z.x+72*z.f*z.g*z.v*z.x-90*z.n*z.v*z.x^2
    -1080*z.L*z.a^3*z.u+20520*z.L*z.a^3*z.v-2160*z.L*z.a^2*z.f*z.v+54*z.L*z.a*z.f^2*z.v
    -1080*z.P*z.b^3*z.u+20520*z.P*z.b^3*z.v-2160*z.P*z.b^2*z.g*z.v+54*z.P*z.b*z.g^2*z.v
    +90*z.Q*z.b*z.v*z.x^2+10800*z.a*z.b*z.v*z.x^2-450*z.a*z.g*z.v*z.x^2-450*z.b*z.f*z.v*z.x^2
    -18*z.n*z.v*z.x^3+16200*z.L*z.a^3*z.v*z.x-1080*z.L*z.a^2*z.f*z.v*z.x+16200*z.P*z.b^3*z.v*z.x
    -1080*z.P*z.b^2*z.g*z.v*z.x+2160*z.a*z.b*z.v*z.x^3+5400*z.L*z.a^3*z.v*z.x^2+5400*z.P*z.b^3*z.v*z.x^2

theorem link3 [CharZero K] (φ : A →+* K) (z : Point A) :
    φ (rep3 z)=54*h3 (move φ z) := by
  simp [rep3,h3,move,map_ofNat]
  ring

def rep4 (z : Point A) :=
    -36*z.n-252*z.Q*z.b+18*z.Q*z.g-12960*z.a*z.b
    +720*z.a*z.g+720*z.b*z.f-36*z.f*z.g+54*z.n*z.t
    -36*z.n*z.x+108*z.r*z.s+108*z.Q*z.b*z.t+6480*z.a*z.b*z.t
    -4320*z.a*z.b*z.x-18*z.c*z.n*z.x-36*z.f*z.g*z.t-10800*z.L*z.a^3
    +1080*z.L*z.a^2*z.f-2*z.L*z.f^3-10800*z.P*z.b^3+1080*z.P*z.b^2*z.g
    -2*z.P*z.g^3-2160*z.a*z.b*z.c*z.x+2160*z.L*z.a^3*z.t+2160*z.P*z.b^3*z.t

theorem link4 [CharZero K] (φ : A →+* K) (z : Point A) :
    φ (rep4 z)=54*h4 (move φ z) := by
  simp [rep4,h4,move,map_ofNat]
  ring

def rep5 (z : Point A) :=
    -36*z.Q-1728*z.a+126*z.f+216*z.s
    +54*z.Q*z.t+2160*z.a*z.t+108*z.c*z.s-108*z.f*z.t
    -6480*z.P*z.b^2+720*z.P*z.b*z.g-18*z.P*z.g^2+54*z.P*z.r^2
    -54*z.f*z.t^2+3240*z.P*z.b^2*z.t-18*z.P*z.g^2*z.t

theorem link5 [CharZero K] (φ : A →+* K) (z : Point A) :
    φ (rep5 z)=54*h5 (move φ z) := by
  simp [rep5,h5,move,map_ofNat]
  ring

def rep6 (z : Point A) :=
    -1728*z.b+126*z.g+216*z.r+2160*z.b*z.t
    +108*z.c*z.r-108*z.g*z.t-6480*z.L*z.a^2+720*z.L*z.a*z.f
    -18*z.L*z.f^2+54*z.L*z.s^2-54*z.g*z.t^2+3240*z.L*z.a^2*z.t
    -18*z.L*z.f^2*z.t

theorem link6 [CharZero K] (φ : A →+* K) (z : Point A) :
    φ (rep6 z)=54*h6 (move φ z) := by
  simp [rep6,h6,move,map_ofNat]
  ring

def rep7 (z : Point A) :=
    18*z.n-378*z.Q*z.b+24*z.Q*z.g+54*z.Q*z.r
    -11664*z.a*z.b+756*z.a*z.g+1728*z.a*z.r+756*z.b*z.f
    +1728*z.b*z.s+54*z.c*z.n-48*z.f*z.g-108*z.f*z.r
    -108*z.g*z.s+72*z.n*z.t+9*z.n*z.x-216*z.r*z.s
    +108*z.Q*z.b*z.c+36*z.Q*z.g*z.t+6480*z.a*z.b*z.c+1080*z.a*z.b*z.x
    -216*z.a*z.c*z.r+1512*z.a*z.g*z.t-216*z.b*z.c*z.s+1512*z.b*z.f*z.t
    -36*z.c*z.f*z.g+36*z.c*z.n*z.x-216*z.f*z.g*z.t-108*z.f*z.r*z.t
    -108*z.g*z.s*z.t+54*z.n*z.t^2+54*z.n*z.t*z.x-16200*z.L*z.a^3
    +3240*z.L*z.a^2*z.s+252*z.L*z.a*z.f^2-108*z.L*z.a*z.s^2-12*z.L*z.f^3
    -18*z.L*z.f^2*z.s-16200*z.P*z.b^3+3240*z.P*z.b^2*z.r+252*z.P*z.b*z.g^2
    -108*z.P*z.b*z.r^2-12*z.P*z.g^3-18*z.P*z.g^2*z.r+54*z.Q*z.b*z.t^2
    +4320*z.a*z.b*z.c*z.x+6480*z.a*z.b*z.t^2+6480*z.a*z.b*z.t*z.x-324*z.a*z.g*z.t^2
    -324*z.b*z.f*z.t^2+27*z.n*z.t^2*z.x+2160*z.L*z.a^3*z.c-4320*z.L*z.a^3*z.t
    +2160*z.L*z.a^2*z.f*z.t-108*z.L*z.a*z.f^2*z.t+2160*z.P*z.b^3*z.c-4320*z.P*z.b^3*z.t
    +2160*z.P*z.b^2*z.g*z.t-108*z.P*z.b*z.g^2*z.t+3240*z.a*z.b*z.t^2*z.x+1080*z.L*z.a^3*z.t^2
    +1080*z.P*z.b^3*z.t^2

theorem link7 [CharZero K] (φ : A →+* K) (z : Point A) :
    φ (rep7 z)=54*h7 (move φ z) := by
  simp [rep7,h7,move,map_ofNat]
  ring

def rep8 (z : Point A) :=
    18*z.Q+648*z.a-36*z.f-54*z.s
    +54*z.Q*z.c+72*z.Q*z.t+2160*z.a*z.c+3024*z.a*z.t
    -108*z.c*z.f-216*z.c*z.s-144*z.f*z.t-324*z.s*z.t
    -5832*z.P*z.b^2+756*z.P*z.b*z.g+1728*z.P*z.b*z.r-24*z.P*z.g^2
    -108*z.P*z.g*z.r-108*z.P*z.r^2+54*z.Q*z.t^2+1944*z.a*z.t^2
    -108*z.c*z.f*z.t-324*z.f*z.t^2-162*z.s*z.t^2+3240*z.P*z.b^2*z.c
    -216*z.P*z.b*z.c*z.r+1512*z.P*z.b*z.g*z.t-18*z.P*z.c*z.g^2-108*z.P*z.g^2*z.t
    -108*z.P*z.g*z.r*z.t-432*z.a*z.t^3+3240*z.P*z.b^2*z.t^2-324*z.P*z.b*z.g*z.t^2

theorem link8 [CharZero K] (φ : A →+* K) (z : Point A) :
    φ (rep8 z)=54*h8 (move φ z) := by
  simp [rep8,h8,move,map_ofNat]
  ring

def rep9 (z : Point A) :=
    648*z.b-36*z.g-54*z.r+2160*z.b*z.c
    +3024*z.b*z.t-108*z.c*z.g-216*z.c*z.r-144*z.g*z.t
    -324*z.r*z.t-5832*z.L*z.a^2+756*z.L*z.a*z.f+1728*z.L*z.a*z.s
    -24*z.L*z.f^2-108*z.L*z.f*z.s-108*z.L*z.s^2+1944*z.b*z.t^2
    -108*z.c*z.g*z.t-324*z.g*z.t^2-162*z.r*z.t^2+3240*z.L*z.a^2*z.c
    -216*z.L*z.a*z.c*z.s+1512*z.L*z.a*z.f*z.t-18*z.L*z.c*z.f^2-108*z.L*z.f^2*z.t
    -108*z.L*z.f*z.s*z.t-432*z.b*z.t^3+3240*z.L*z.a^2*z.t^2-324*z.L*z.a*z.f*z.t^2

theorem link9 [CharZero K] (φ : A →+* K) (z : Point A) :
    φ (rep9 z)=54*h9 (move φ z) := by
  simp [rep9,h9,move,map_ofNat]
  ring

def rep10 (z : Point A) :=
    -18*z.n+216*z.Q*z.b-18*z.Q*z.g-18*z.Q*z.r
    -1728*z.Z*z.b+126*z.Z*z.g+216*z.Z*z.r+27648*z.a*z.b
    -2268*z.a*z.g-3186*z.a*z.r-2268*z.b*z.f-3186*z.b*z.s
    -90*z.c*z.n+180*z.f*z.g+252*z.f*z.r+252*z.g*z.s
    -180*z.n*z.t-9*z.n*z.x+324*z.r*z.s-486*z.Q*z.b*z.c
    -1512*z.Q*z.b*z.t+36*z.Q*z.c*z.g+36*z.Q*z.c*z.r+108*z.Q*z.g*z.t
    +108*z.Q*z.r*z.t+2160*z.Z*z.b*z.t+108*z.Z*z.c*z.r-108*z.Z*z.g*z.t
    -32400*z.a*z.b*z.c-107136*z.a*z.b*z.t-1080*z.a*z.b*z.x+1836*z.a*z.c*z.g
    +1080*z.a*z.c*z.r+6048*z.a*z.g*z.t+5508*z.a*z.r*z.t+1836*z.b*z.c*z.f
    +1080*z.b*z.c*z.s+6048*z.b*z.f*z.t+5508*z.b*z.s*z.t-108*z.c*z.f*z.g
    -72*z.c*z.f*z.r-72*z.c*z.g*z.s+108*z.c*z.n*z.t-54*z.c*z.n*z.x
    -324*z.f*z.g*z.t-324*z.f*z.r*z.t-324*z.g*z.s*z.t+216*z.n*z.t^2
    -126*z.n*z.t*z.x-216*z.r*z.s*z.t+92880*z.L*z.a^3-17226*z.L*z.a^2*z.f
    -15120*z.L*z.a^2*z.s+1008*z.L*z.a*z.f^2+1836*z.L*z.a*z.f*z.s+540*z.L*z.a*z.s^2
    -18*z.L*z.f^3-54*z.L*z.f^2*z.s-36*z.L*z.f*z.s^2+92880*z.P*z.b^3
    -17226*z.P*z.b^2*z.g-15120*z.P*z.b^2*z.r+1008*z.P*z.b*z.g^2+1836*z.P*z.b*z.g*z.r
    +540*z.P*z.b*z.r^2-18*z.P*z.g^3-54*z.P*z.g^2*z.r-36*z.P*z.g*z.r^2
    +108*z.Q*z.b*z.c*z.t+324*z.Q*z.b*z.t^2-54*z.Z*z.g*z.t^2+12960*z.a*z.b*z.c*z.t
    -6480*z.a*z.b*z.c*z.x+37584*z.a*z.b*z.t^2-15120*z.a*z.b*z.t*z.x-324*z.a*z.c*z.g*z.t
    -972*z.a*z.g*z.t^2-486*z.a*z.r*z.t^2-324*z.b*z.c*z.f*z.t-972*z.b*z.f*z.t^2
    -486*z.b*z.s*z.t^2+36*z.c*z.n*z.t*z.x+18*z.n*z.t^3+81*z.n*z.t^2*z.x
    -20520*z.L*z.a^3*z.c-105840*z.L*z.a^3*z.t+2160*z.L*z.a^2*z.c*z.f+540*z.L*z.a^2*z.c*z.s
    +11988*z.L*z.a^2*z.f*z.t+6480*z.L*z.a^2*z.s*z.t-54*z.L*z.a*z.c*z.f^2-324*z.L*z.a*z.f^2*z.t
    -324*z.L*z.a*z.f*z.s*z.t-20520*z.P*z.b^3*z.c-105840*z.P*z.b^3*z.t+2160*z.P*z.b^2*z.c*z.g
    +540*z.P*z.b^2*z.c*z.r+11988*z.P*z.b^2*z.g*z.t+6480*z.P*z.b^2*z.r*z.t-54*z.P*z.b*z.c*z.g^2
    -324*z.P*z.b*z.g^2*z.t-324*z.P*z.b*z.g*z.r*z.t+4320*z.a*z.b*z.c*z.t*z.x-432*z.a*z.b*z.t^3
    +9720*z.a*z.b*z.t^2*z.x+2160*z.L*z.a^3*z.c*z.t+12960*z.L*z.a^3*z.t^2-486*z.L*z.a^2*z.f*z.t^2
    +2160*z.P*z.b^3*z.c*z.t+12960*z.P*z.b^3*z.t^2-486*z.P*z.b^2*z.g*z.t^2

theorem link10 [CharZero K] (φ : A →+* K) (z : Point A) :
    φ (rep10 z)=54*h10 (move φ z) := by
  simp [rep10,h10,move,map_ofNat]
  ring

#print axioms link0
#print axioms link1
#print axioms link2
#print axioms link3
#print axioms link4
#print axioms link5
#print axioms link6
#print axioms link7
#print axioms link8
#print axioms link9
#print axioms link10
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
