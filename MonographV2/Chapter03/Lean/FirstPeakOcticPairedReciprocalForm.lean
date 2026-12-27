import FirstPeakOcticPairedIntegral
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

/-! The identity H = z J removes every negative power of z. Multiplication by 54 clears all denominators in the reciprocal equations. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {K : Type} [Field K]

variable {R : Type} [CommRing R]

def f1 (q : Point R) (z k v : R) :=
    -432*q.a*v+54*q.f*k-18*q.Q*v*z-2160*q.a*v*z
    +90*q.f*v*z-54*q.Q*v*z^2-3240*q.a*v*z^2+270*q.f*v*z^2
    -54*q.s*v*z^2-1080*q.P*q.b^2*v*z-54*q.Q*v*z^3-2160*q.a*v*z^3
    +108*q.f*v*z^3-3240*q.P*q.b^2*v*z^2-3240*q.P*q.b^2*v*z^3+18*q.P*q.g^2*v*z^3

def f2 (q : Point R) (z k v : R) :=
    -432*q.b*v+54*q.g*k-2160*q.b*v*z+90*q.g*v*z
    -3240*q.b*v*z^2+270*q.g*v*z^2-54*q.r*v*z^2-1080*q.L*q.a^2*v*z
    -2160*q.b*v*z^3+108*q.g*v*z^3-3240*q.L*q.a^2*v*z^2-3240*q.L*q.a^2*v*z^3
    +18*q.L*q.f^2*v*z^3

def f3 (q : Point R) (z J k v : R) :=
    -27*J*k-54*J*k*z-18*J*v*z-54*q.Q*q.b*k
    +4320*q.a*q.b*v+162*q.a*q.g*k+162*q.b*q.f*k-90*J*v*z^2
    +90*q.Q*q.b*v*z+21600*q.a*q.b*v*z-450*q.a*q.g*v*z-450*q.b*q.f*v*z
    -54*J*v*z^3-1080*q.L*q.a^3*k-1080*q.P*q.b^3*k+270*q.Q*q.b*v*z^2
    -18*q.Q*q.g*v*z^2+32400*q.a*q.b*v*z^2-1350*q.a*q.g*v*z^2+270*q.a*q.r*v*z^2
    -1350*q.b*q.f*v*z^2+270*q.b*q.s*v*z^2+72*q.f*q.g*v*z^2+90*J*v*z^4
    +5400*q.L*q.a^3*v*z+5400*q.P*q.b^3*v*z+486*q.Q*q.b*v*z^3-36*q.Q*q.g*v*z^3
    +21600*q.a*q.b*v*z^3-1836*q.a*q.g*v*z^3-1836*q.b*q.f*v*z^3+108*q.f*q.g*v*z^3
    +16200*q.L*q.a^3*v*z^2-1080*q.L*q.a^2*q.f*v*z^2+16200*q.P*q.b^3*v*z^2-1080*q.P*q.b^2*q.g*v*z^2
    +20520*q.L*q.a^3*v*z^3-2160*q.L*q.a^2*q.f*v*z^3+54*q.L*q.a*q.f^2*v*z^3+20520*q.P*q.b^3*v*z^3
    -2160*q.P*q.b^2*q.g*v*z^3+54*q.P*q.b*q.g^2*v*z^3

def f4 (q : Point R) (z J : R) :=
    -36*J-18*J*q.c-36*J*z-252*q.Q*q.b
    +18*q.Q*q.g-8640*q.a*q.b+720*q.a*q.g+720*q.b*q.f
    -36*q.f*q.g+108*q.r*q.s+54*J*q.t*z+108*q.Q*q.b*q.t
    -36*q.f*q.g*q.t-10800*q.L*q.a^3+1080*q.L*q.a^2*q.f-2*q.L*q.f^3
    -10800*q.P*q.b^3+1080*q.P*q.b^2*q.g-2*q.P*q.g^3+2160*q.L*q.a^3*q.t
    +2160*q.P*q.b^3*q.t

def f5 (q : Point R) :=
    -36*q.Q-1728*q.a+126*q.f+216*q.s
    +54*q.Q*q.t+2160*q.a*q.t+108*q.c*q.s-108*q.f*q.t
    -6480*q.P*q.b^2+720*q.P*q.b*q.g-18*q.P*q.g^2+54*q.P*q.r^2
    -54*q.f*q.t^2+3240*q.P*q.b^2*q.t-18*q.P*q.g^2*q.t

def f6 (q : Point R) :=
    -1728*q.b+126*q.g+216*q.r+2160*q.b*q.t
    +108*q.c*q.r-108*q.g*q.t-6480*q.L*q.a^2+720*q.L*q.a*q.f
    -18*q.L*q.f^2+54*q.L*q.s^2-54*q.g*q.t^2+3240*q.L*q.a^2*q.t
    -18*q.L*q.f^2*q.t

def f7 (q : Point R) (z J : R) :=
    9*J+36*J*q.c+54*J*q.t+18*J*z
    -378*q.Q*q.b+24*q.Q*q.g+54*q.Q*q.r-13824*q.a*q.b
    +756*q.a*q.g+1728*q.a*q.r+756*q.b*q.f+1728*q.b*q.s
    -48*q.f*q.g-108*q.f*q.r-108*q.g*q.s-216*q.r*q.s
    +54*J*q.c*z+27*J*q.t^2+72*J*q.t*z+108*q.Q*q.b*q.c
    +36*q.Q*q.g*q.t-8640*q.a*q.b*q.t-216*q.a*q.c*q.r+1512*q.a*q.g*q.t
    -216*q.b*q.c*q.s+1512*q.b*q.f*q.t-36*q.c*q.f*q.g-216*q.f*q.g*q.t
    -108*q.f*q.r*q.t-108*q.g*q.s*q.t+54*J*q.t^2*z-16200*q.L*q.a^3
    +3240*q.L*q.a^2*q.s+252*q.L*q.a*q.f^2-108*q.L*q.a*q.s^2-12*q.L*q.f^3
    -18*q.L*q.f^2*q.s-16200*q.P*q.b^3+3240*q.P*q.b^2*q.r+252*q.P*q.b*q.g^2
    -108*q.P*q.b*q.r^2-12*q.P*q.g^3-18*q.P*q.g^2*q.r+54*q.Q*q.b*q.t^2
    -324*q.a*q.g*q.t^2-324*q.b*q.f*q.t^2+2160*q.L*q.a^3*q.c-4320*q.L*q.a^3*q.t
    +2160*q.L*q.a^2*q.f*q.t-108*q.L*q.a*q.f^2*q.t+2160*q.P*q.b^3*q.c-4320*q.P*q.b^3*q.t
    +2160*q.P*q.b^2*q.g*q.t-108*q.P*q.b*q.g^2*q.t+1080*q.L*q.a^3*q.t^2+1080*q.P*q.b^3*q.t^2

def f8 (q : Point R) :=
    18*q.Q+648*q.a-36*q.f-54*q.s
    +54*q.Q*q.c+72*q.Q*q.t+2160*q.a*q.c+3024*q.a*q.t
    -108*q.c*q.f-216*q.c*q.s-144*q.f*q.t-324*q.s*q.t
    -5832*q.P*q.b^2+756*q.P*q.b*q.g+1728*q.P*q.b*q.r-24*q.P*q.g^2
    -108*q.P*q.g*q.r-108*q.P*q.r^2+54*q.Q*q.t^2+1944*q.a*q.t^2
    -108*q.c*q.f*q.t-324*q.f*q.t^2-162*q.s*q.t^2+3240*q.P*q.b^2*q.c
    -216*q.P*q.b*q.c*q.r+1512*q.P*q.b*q.g*q.t-18*q.P*q.c*q.g^2-108*q.P*q.g^2*q.t
    -108*q.P*q.g*q.r*q.t-432*q.a*q.t^3+3240*q.P*q.b^2*q.t^2-324*q.P*q.b*q.g*q.t^2

def f9 (q : Point R) :=
    648*q.b-36*q.g-54*q.r+2160*q.b*q.c
    +3024*q.b*q.t-108*q.c*q.g-216*q.c*q.r-144*q.g*q.t
    -324*q.r*q.t-5832*q.L*q.a^2+756*q.L*q.a*q.f+1728*q.L*q.a*q.s
    -24*q.L*q.f^2-108*q.L*q.f*q.s-108*q.L*q.s^2+1944*q.b*q.t^2
    -108*q.c*q.g*q.t-324*q.g*q.t^2-162*q.r*q.t^2+3240*q.L*q.a^2*q.c
    -216*q.L*q.a*q.c*q.s+1512*q.L*q.a*q.f*q.t-18*q.L*q.c*q.f^2-108*q.L*q.f^2*q.t
    -108*q.L*q.f*q.s*q.t-432*q.b*q.t^3+3240*q.L*q.a^2*q.t^2-324*q.L*q.a*q.f*q.t^2

def f10 (q : Point R) (z J : R) :=
    -9*J-54*J*q.c-126*J*q.t-18*J*z
    +216*q.Q*q.b-18*q.Q*q.g-18*q.Q*q.r-1728*q.Z*q.b
    +126*q.Z*q.g+216*q.Z*q.r+29808*q.a*q.b-2268*q.a*q.g
    -3186*q.a*q.r-2268*q.b*q.f-3186*q.b*q.s+180*q.f*q.g
    +252*q.f*q.r+252*q.g*q.s+324*q.r*q.s+36*J*q.c*q.t
    -90*J*q.c*z+81*J*q.t^2-180*J*q.t*z-486*q.Q*q.b*q.c
    -1512*q.Q*q.b*q.t+36*q.Q*q.c*q.g+36*q.Q*q.c*q.r+108*q.Q*q.g*q.t
    +108*q.Q*q.r*q.t+2160*q.Z*q.b*q.t+108*q.Z*q.c*q.r-108*q.Z*q.g*q.t
    -21600*q.a*q.b*q.c-85536*q.a*q.b*q.t+1836*q.a*q.c*q.g+1080*q.a*q.c*q.r
    +6048*q.a*q.g*q.t+5508*q.a*q.r*q.t+1836*q.b*q.c*q.f+1080*q.b*q.c*q.s
    +6048*q.b*q.f*q.t+5508*q.b*q.s*q.t-108*q.c*q.f*q.g-72*q.c*q.f*q.r
    -72*q.c*q.g*q.s-324*q.f*q.g*q.t-324*q.f*q.r*q.t-324*q.g*q.s*q.t
    -216*q.r*q.s*q.t+108*J*q.c*q.t*z+216*J*q.t^2*z+92880*q.L*q.a^3
    -17226*q.L*q.a^2*q.f-15120*q.L*q.a^2*q.s+1008*q.L*q.a*q.f^2+1836*q.L*q.a*q.f*q.s
    +540*q.L*q.a*q.s^2-18*q.L*q.f^3-54*q.L*q.f^2*q.s-36*q.L*q.f*q.s^2
    +92880*q.P*q.b^3-17226*q.P*q.b^2*q.g-15120*q.P*q.b^2*q.r+1008*q.P*q.b*q.g^2
    +1836*q.P*q.b*q.g*q.r+540*q.P*q.b*q.r^2-18*q.P*q.g^3-54*q.P*q.g^2*q.r
    -36*q.P*q.g*q.r^2+108*q.Q*q.b*q.c*q.t+324*q.Q*q.b*q.t^2-54*q.Z*q.g*q.t^2
    +11664*q.a*q.b*q.t^2-324*q.a*q.c*q.g*q.t-972*q.a*q.g*q.t^2-486*q.a*q.r*q.t^2
    -324*q.b*q.c*q.f*q.t-972*q.b*q.f*q.t^2-486*q.b*q.s*q.t^2+18*J*q.t^3*z
    -20520*q.L*q.a^3*q.c-105840*q.L*q.a^3*q.t+2160*q.L*q.a^2*q.c*q.f+540*q.L*q.a^2*q.c*q.s
    +11988*q.L*q.a^2*q.f*q.t+6480*q.L*q.a^2*q.s*q.t-54*q.L*q.a*q.c*q.f^2-324*q.L*q.a*q.f^2*q.t
    -324*q.L*q.a*q.f*q.s*q.t-20520*q.P*q.b^3*q.c-105840*q.P*q.b^3*q.t+2160*q.P*q.b^2*q.c*q.g
    +540*q.P*q.b^2*q.c*q.r+11988*q.P*q.b^2*q.g*q.t+6480*q.P*q.b^2*q.r*q.t-54*q.P*q.b*q.c*q.g^2
    -324*q.P*q.b*q.g^2*q.t-324*q.P*q.b*q.g*q.r*q.t-2592*q.a*q.b*q.t^3+2160*q.L*q.a^3*q.c*q.t
    +12960*q.L*q.a^3*q.t^2-486*q.L*q.a^2*q.f*q.t^2+2160*q.P*q.b^3*q.c*q.t+12960*q.P*q.b^3*q.t^2
    -486*q.P*q.b^2*q.g*q.t^2

def flux (q : Point R) (z J k v : R) : Fin 11 → R :=
  ![0,f1 q z k v,
    f2 q z k v,
    f3 q z J k v,
    f4 q z J,
    f5 q,
    f6 q,
    f7 q z J,
    f8 q,
    f9 q,
    f10 q z J]

theorem flux_move (φ : R →+* K) (q : Point R) (z J k v : R) (i : Fin 11) :
    φ (flux q z J k v i)=flux (move φ q) (φ z) (φ J) (φ k) (φ v) i := by
  fin_cases i <;> simp [map_ofNat,move,flux,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10]

def changeX (q : Point K) (z J k : K) : Point K :=
  {q with x:=z⁻¹,u:=k*z⁻¹^3,v:=1,n:=J*z-120*q.a*q.b}

theorem flux_read [CharZero K] (q : Point K) (z J k : K) (nz : z≠0) (i : Fin 11) (hi : i≠0) :
    flux q z J k 1 i =
      54*(if i.val<4 then z^3 else 1)*
        (![0,h1 (changeX q z J k),h2 (changeX q z J k),h3 (changeX q z J k),
          h4 (changeX q z J k),h5 (changeX q z J k),h6 (changeX q z J k),
          h7 (changeX q z J k),h8 (changeX q z J k),h9 (changeX q z J k),
          h10 (changeX q z J k)] : Fin 11 → K) i := by
  fin_cases i
  · exact False.elim (hi rfl)
  · norm_num [flux,f1,changeX,h1]
    field_simp
    ring
  · norm_num [flux,f2,changeX,h2]
    field_simp
    ring
  · norm_num [flux,f3,changeX,h3]
    field_simp
    ring
  · norm_num [flux,f4,changeX,h4]
    field_simp
    ring
  · norm_num [flux,f5,changeX,h5]
    ring
  · norm_num [flux,f6,changeX,h6]
    ring
  · norm_num [flux,f7,changeX,h7]
    field_simp
    ring
  · norm_num [flux,f8,changeX,h8]
    ring
  · norm_num [flux,f9,changeX,h9]
    ring
  · norm_num [flux,f10,changeX,h10]
    field_simp
    ring

#print axioms flux
#print axioms flux_move
#print axioms flux_read
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
