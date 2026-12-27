import FirstPeakOcticPairedWallRegular

/-! The six first quotients on the vertical face including all higher powers of the common scale. Integer coefficients permit direct specialization to a residue field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {K : Type} [Field K]

structure Velocity (R : Type) where
  x : R
  u : R
  d : R
  s : R
  r : R

variable {R : Type} [CommRing R]

def transport (φ : R →+* K) (w : Velocity R) : Velocity K :=
  ⟨φ w.x,φ w.u,φ w.d,φ w.s,φ w.r⟩

def slide (q : Point R) (w : Velocity R) (z c : R) : Point R :=
  {q with x:=z*w.x,u:=2*q.t+z*w.u,c:=c,v:=1,s:=z*w.s,r:=z*w.r}

def lower (i : Fin 6) : Fin 11 := ⟨4+i.val,by omega⟩
def upper (i : Fin 6) : Fin 11 := ⟨i.val-3,by omega⟩
def pairedRow (p : Fin 11 → R) (i : Fin 6) : R :=
  if 3≤ i.val then p (upper i) else 0

def jump4 (q : Point R) (w : Velocity R) (z : R) :=
    -36*w.d*q.n-18*q.n*w.x-252*q.Q*q.b*w.d+18*q.Q*w.d*q.g
    -12960*q.a*q.b*w.d-2160*q.a*q.b*w.x+720*q.a*w.d*q.g+720*q.b*w.d*q.f
    -36*w.d*q.f*q.g+54*w.d*q.n*q.t+108*q.Q*q.b*w.d*q.t+6480*q.a*q.b*w.d*q.t
    -36*w.d*q.f*q.g*q.t-36*w.d*q.n*w.x*z-10800*q.L*q.a^3*w.d+1080*q.L*q.a^2*w.d*q.f
    -2*q.L*w.d*q.f^3-10800*q.P*q.b^3*w.d+1080*q.P*q.b^2*w.d*q.g-2*q.P*w.d*q.g^3
    -4320*q.a*q.b*w.d*w.x*z+108*w.d*w.r*w.s*z^2+2160*q.L*q.a^3*w.d*q.t+2160*q.P*q.b^3*w.d*q.t

def jump5 (q : Point R) (w : Velocity R) (z : R) :=
    108*w.s-36*q.Q*w.d-1728*q.a*w.d+126*w.d*q.f
    +54*q.Q*w.d*q.t+2160*q.a*w.d*q.t-108*w.d*q.f*q.t+216*w.d*w.s*z
    -6480*q.P*q.b^2*w.d+720*q.P*q.b*w.d*q.g-18*q.P*w.d*q.g^2-54*w.d*q.f*q.t^2
    +3240*q.P*q.b^2*w.d*q.t-18*q.P*w.d*q.g^2*q.t+54*q.P*w.d*w.r^2*z^2

def jump6 (q : Point R) (w : Velocity R) (z : R) :=
    108*w.r-1728*q.b*w.d+126*w.d*q.g+2160*q.b*w.d*q.t
    -108*w.d*q.g*q.t+216*w.d*w.r*z-6480*q.L*q.a^2*w.d+720*q.L*q.a*w.d*q.f
    -18*q.L*w.d*q.f^2-54*w.d*q.g*q.t^2+3240*q.L*q.a^2*w.d*q.t-18*q.L*w.d*q.f^2*q.t
    +54*q.L*w.d*w.s^2*z^2

def jump7 (q : Point R) (w : Velocity R) (z : R) :=
    -216*q.a*w.r-216*q.b*w.s+18*w.d*q.n-18*q.n*w.x
    -378*q.Q*q.b*w.d-54*q.Q*q.b*w.x+24*q.Q*w.d*q.g-11664*q.a*q.b*w.d
    -2160*q.a*q.b*w.x+756*q.a*w.d*q.g+756*q.b*w.d*q.f-48*w.d*q.f*q.g
    +72*w.d*q.n*q.t+36*q.Q*w.d*q.g*q.t+54*q.Q*w.d*w.r*z+1512*q.a*w.d*q.g*q.t
    +1728*q.a*w.d*w.r*z+1512*q.b*w.d*q.f*q.t+1728*q.b*w.d*w.s*z-216*w.d*q.f*q.g*q.t
    -108*w.d*q.f*w.r*z-108*w.d*q.g*w.s*z+54*w.d*q.n*q.t^2+9*w.d*q.n*w.x*z
    -9*q.n*w.x^2*z-16200*q.L*q.a^3*w.d-1080*q.L*q.a^3*w.x+252*q.L*q.a*w.d*q.f^2
    -12*q.L*w.d*q.f^3-16200*q.P*q.b^3*w.d-1080*q.P*q.b^3*w.x+252*q.P*q.b*w.d*q.g^2
    -12*q.P*w.d*q.g^3+54*q.Q*q.b*w.d*q.t^2+6480*q.a*q.b*w.d*q.t^2+1080*q.a*q.b*w.d*w.x*z
    -1080*q.a*q.b*w.x^2*z-324*q.a*w.d*q.g*q.t^2-324*q.b*w.d*q.f*q.t^2-108*w.d*q.f*w.r*q.t*z
    -108*w.d*q.g*w.s*q.t*z+54*w.d*q.n*q.t*w.x*z-216*w.d*w.r*w.s*z^2-4320*q.L*q.a^3*w.d*q.t
    +2160*q.L*q.a^2*w.d*q.f*q.t+3240*q.L*q.a^2*w.d*w.s*z-108*q.L*q.a*w.d*q.f^2*q.t-18*q.L*w.d*q.f^2*w.s*z
    -4320*q.P*q.b^3*w.d*q.t+2160*q.P*q.b^2*w.d*q.g*q.t+3240*q.P*q.b^2*w.d*w.r*z-108*q.P*q.b*w.d*q.g^2*q.t
    -18*q.P*w.d*q.g^2*w.r*z+6480*q.a*q.b*w.d*q.t*w.x*z+27*w.d*q.n*q.t^2*w.x*z+1080*q.L*q.a^3*w.d*q.t^2
    -108*q.L*q.a*w.d*w.s^2*z^2+1080*q.P*q.b^3*w.d*q.t^2-108*q.P*q.b*w.d*w.r^2*z^2+3240*q.a*q.b*w.d*q.t^2*w.x*z

def jump8 (q : Point R) (w : Velocity R) (z : R) :=
    -216*w.s+18*q.Q*w.d-54*q.Q*w.x+648*q.a*w.d
    -3240*q.a*w.x-36*w.d*q.f+54*q.f*w.u+270*q.f*w.x
    -216*q.P*q.b*w.r+72*q.Q*w.d*q.t+3024*q.a*w.d*q.t-144*w.d*q.f*q.t
    -54*w.d*w.s*z-54*w.s*w.x*z-5832*q.P*q.b^2*w.d-3240*q.P*q.b^2*w.x
    +756*q.P*q.b*w.d*q.g-24*q.P*w.d*q.g^2+54*q.Q*w.d*q.t^2-18*q.Q*w.x^2*z
    +1944*q.a*w.d*q.t^2-2160*q.a*w.x^2*z-324*w.d*q.f*q.t^2-324*w.d*w.s*q.t*z
    +90*q.f*w.x^2*z+1512*q.P*q.b*w.d*q.g*q.t+1728*q.P*q.b*w.d*w.r*z-108*q.P*w.d*q.g^2*q.t
    -108*q.P*w.d*q.g*w.r*z-432*q.a*w.d*q.t^3-162*w.d*w.s*q.t^2*z+3240*q.P*q.b^2*w.d*q.t^2
    -1080*q.P*q.b^2*w.x^2*z-324*q.P*q.b*w.d*q.g*q.t^2-108*q.P*w.d*q.g*w.r*q.t*z-108*q.P*w.d*w.r^2*z^2
    -432*q.a*w.x^3*z^2

def jump9 (q : Point R) (w : Velocity R) (z : R) :=
    -216*w.r+648*q.b*w.d-3240*q.b*w.x-36*w.d*q.g
    +54*q.g*w.u+270*q.g*w.x-216*q.L*q.a*w.s+3024*q.b*w.d*q.t
    -144*w.d*q.g*q.t-54*w.d*w.r*z-54*w.r*w.x*z-5832*q.L*q.a^2*w.d
    -3240*q.L*q.a^2*w.x+756*q.L*q.a*w.d*q.f-24*q.L*w.d*q.f^2+1944*q.b*w.d*q.t^2
    -2160*q.b*w.x^2*z-324*w.d*q.g*q.t^2-324*w.d*w.r*q.t*z+90*q.g*w.x^2*z
    +1512*q.L*q.a*w.d*q.f*q.t+1728*q.L*q.a*w.d*w.s*z-108*q.L*w.d*q.f^2*q.t-108*q.L*w.d*q.f*w.s*z
    -432*q.b*w.d*q.t^3-162*w.d*w.r*q.t^2*z+3240*q.L*q.a^2*w.d*q.t^2-1080*q.L*q.a^2*w.x^2*z
    -324*q.L*q.a*w.d*q.f*q.t^2-108*q.L*w.d*q.f*w.s*q.t*z-108*q.L*w.d*w.s^2*z^2-432*q.b*w.x^3*z^2

def jump (q : Point R) (w : Velocity R) (z : R) : Fin 6 → R :=
  ![jump4 q w z,jump5 q w z,jump6 q w z,jump7 q w z,jump8 q w z,jump9 q w z]

theorem jump_map (φ : R →+* K) (q : Point R) (w : Velocity R) (z : R) (i : Fin 6) :
    φ (jump q w z i)=jump (move φ q) (transport φ w) (φ z) i := by
  fin_cases i <;> simp [map_ofNat,jump,jump4,jump5,jump6,jump7,jump8,jump9,move,transport]

theorem jump_formula [CharZero K] (q : Point K) (w : Velocity K) (z : K) (i : Fin 6) :
    z*jump q w z i=54*(raw (slide q w z 1) (lower i)-raw (slide q w z 0) (lower i)+
      z*w.d*raw (slide q w z 0) (lower i)+pairedRow (raw (slide q w z 0)) i) := by
  fin_cases i
  · change z*jump4 q w z=54*(h4 (slide q w z 1)-h4 (slide q w z 0)+
      z*w.d*h4 (slide q w z 0)+0)
    simp only [jump4,h4,slide]
    ring
  · change z*jump5 q w z=54*(h5 (slide q w z 1)-h5 (slide q w z 0)+
      z*w.d*h5 (slide q w z 0)+0)
    simp only [jump5,h5,slide]
    ring
  · change z*jump6 q w z=54*(h6 (slide q w z 1)-h6 (slide q w z 0)+
      z*w.d*h6 (slide q w z 0)+0)
    simp only [jump6,h6,slide]
    ring
  · change z*jump7 q w z=54*(h7 (slide q w z 1)-h7 (slide q w z 0)+
      z*w.d*h7 (slide q w z 0)+h0 (slide q w z 0))
    simp only [jump7,h7,slide,h0]
    ring
  · change z*jump8 q w z=54*(h8 (slide q w z 1)-h8 (slide q w z 0)+
      z*w.d*h8 (slide q w z 0)+h1 (slide q w z 0))
    simp only [jump8,h8,slide,h1]
    ring
  · change z*jump9 q w z=54*(h9 (slide q w z 1)-h9 (slide q w z 0)+
      z*w.d*h9 (slide q w z 0)+h2 (slide q w z 0))
    simp only [jump9,h9,slide,h2]
    ring

#print axioms jump_map
#print axioms jump_formula
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
