import FirstPeakOcticPairedWallRegular

/-! Single bivariate transform for the reciprocal quartic chart. The parameters z and l clear both pole scales simultaneously. The seventh low displacement keeps the full triangular correction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {K : Type} [Field K]

variable {R : Type} [CommRing R]

def bottom (i : Fin 7) : Fin 11 := ⟨4+i.val,by omega⟩
def exponent (i : Fin 7) : ℕ := if i.val<4 then 2 else 3

def roof4 (q : Point R) (z l k d j : R) :=
    -18*d*j*z+54*k*l*q.n*z+108*q.Q*q.b*k*l*z+6480*q.a*q.b*k*l*z
    -36*q.f*q.g*k*l*z+108*k*l^2*q.r*q.s-36*j*k*l^2*z^2-36*k*l^2*q.n*z^2
    +2160*q.L*q.a^3*k*l*z+2160*q.P*q.b^3*k*l*z-252*q.Q*q.b*k*l^2*z^2+18*q.Q*q.g*k*l^2*z^2
    -12960*q.a*q.b*k*l^2*z^2+720*q.a*q.g*k*l^2*z^2+720*q.b*q.f*k*l^2*z^2-36*q.f*q.g*k*l^2*z^2
    -10800*q.L*q.a^3*k*l^2*z^2+1080*q.L*q.a^2*q.f*k*l^2*z^2-2*q.L*q.f^3*k*l^2*z^2-10800*q.P*q.b^3*k*l^2*z^2
    +1080*q.P*q.b^2*q.g*k*l^2*z^2-2*q.P*q.g^3*k*l^2*z^2

def roof5 (q : Point R) (z l k d : R) :=
    108*d*q.s-54*q.f*k+54*q.Q*k*l*z+2160*q.a*k*l*z
    -108*q.f*k*l*z+216*k*l^2*q.s*z+3240*q.P*q.b^2*k*l*z-18*q.P*q.g^2*k*l*z
    +54*q.P*k*l^2*q.r^2-36*q.Q*k*l^2*z^2-1728*q.a*k*l^2*z^2+126*q.f*k*l^2*z^2
    -6480*q.P*q.b^2*k*l^2*z^2+720*q.P*q.b*q.g*k*l^2*z^2-18*q.P*q.g^2*k*l^2*z^2

def roof6 (q : Point R) (z l k d : R) :=
    108*d*q.r-54*q.g*k+2160*q.b*k*l*z-108*q.g*k*l*z
    +216*k*l^2*q.r*z+3240*q.L*q.a^2*k*l*z-18*q.L*q.f^2*k*l*z+54*q.L*k*l^2*q.s^2
    -1728*q.b*k*l^2*z^2+126*q.g*k*l^2*z^2-6480*q.L*q.a^2*k*l^2*z^2+720*q.L*q.a*q.f*k*l^2*z^2
    -18*q.L*q.f^2*k*l^2*z^2

def roof7 (q : Point R) (z l k d j : R) :=
    27*j*k+54*k*q.n+54*q.Q*q.b*k+6480*q.a*q.b*k
    -216*q.a*d*q.r-324*q.a*q.g*k-216*q.b*d*q.s-324*q.b*q.f*k
    +36*d*j*z+54*d*q.n*z+108*q.Q*q.b*d*z+6480*q.a*q.b*d*z
    -36*d*q.f*q.g*z-108*q.f*k*l*q.r-108*q.g*k*l*q.s+54*j*k*l*z
    +72*k*l*q.n*z+1080*q.L*q.a^3*k+1080*q.P*q.b^3*k+36*q.Q*q.g*k*l*z
    +1512*q.a*q.g*k*l*z+1512*q.b*q.f*k*l*z-216*q.f*q.g*k*l*z-216*k*l^2*q.r*q.s
    +2160*q.L*q.a^3*d*z+2160*q.P*q.b^3*d*z+54*q.Q*k*l^2*q.r*z+1728*q.a*k*l^2*q.r*z
    +1728*q.b*k*l^2*q.s*z-108*q.f*k*l^2*q.r*z-108*q.g*k*l^2*q.s*z+9*j*k*l^2*z^2
    +18*k*l^2*q.n*z^2-4320*q.L*q.a^3*k*l*z+2160*q.L*q.a^2*q.f*k*l*z-108*q.L*q.a*q.f^2*k*l*z
    -108*q.L*q.a*k*l^2*q.s^2-4320*q.P*q.b^3*k*l*z+2160*q.P*q.b^2*q.g*k*l*z-108*q.P*q.b*q.g^2*k*l*z
    -108*q.P*q.b*k*l^2*q.r^2-378*q.Q*q.b*k*l^2*z^2+24*q.Q*q.g*k*l^2*z^2-11664*q.a*q.b*k*l^2*z^2
    +756*q.a*q.g*k*l^2*z^2+756*q.b*q.f*k*l^2*z^2-48*q.f*q.g*k*l^2*z^2+3240*q.L*q.a^2*k*l^2*q.s*z
    -18*q.L*q.f^2*k*l^2*q.s*z+3240*q.P*q.b^2*k*l^2*q.r*z-18*q.P*q.g^2*k*l^2*q.r*z-16200*q.L*q.a^3*k*l^2*z^2
    +252*q.L*q.a*q.f^2*k*l^2*z^2-12*q.L*q.f^3*k*l^2*z^2-16200*q.P*q.b^3*k*l^2*z^2+252*q.P*q.b*q.g^2*k*l^2*z^2
    -12*q.P*q.g^3*k*l^2*z^2

def roof8 (q : Point R) (z l k d : R) :=
    -432*q.a*k-108*d*q.f*z-162*k*l*q.s+54*q.Q*k*l*z
    +1944*q.a*k*l*z-216*d*l*q.s*z-324*q.f*k*l*z+54*q.Q*d*l*z^2
    +2160*q.a*d*l*z^2-108*d*q.f*l*z^2-324*k*l^2*q.s*z+3240*q.P*q.b^2*k*l*z
    -216*q.P*q.b*d*l*q.r*z-324*q.P*q.b*q.g*k*l*z+72*q.Q*k*l^2*z^2+3024*q.a*k*l^2*z^2
    -144*q.f*k*l^2*z^2+3240*q.P*q.b^2*d*l*z^2-18*q.P*d*q.g^2*l*z^2-108*q.P*q.g*k*l^2*q.r*z
    -54*k*l^3*q.s*z^2+1512*q.P*q.b*q.g*k*l^2*z^2-108*q.P*q.g^2*k*l^2*z^2-108*q.P*k*l^3*q.r^2*z
    +18*q.Q*k*l^3*z^3+648*q.a*k*l^3*z^3-36*q.f*k*l^3*z^3+1728*q.P*q.b*k*l^3*q.r*z^2
    -108*q.P*q.g*k*l^3*q.r*z^2-5832*q.P*q.b^2*k*l^3*z^3+756*q.P*q.b*q.g*k*l^3*z^3-24*q.P*q.g^2*k*l^3*z^3

def roof9 (q : Point R) (z l k d : R) :=
    -432*q.b*k-108*d*q.g*z-162*k*l*q.r+1944*q.b*k*l*z
    -216*d*l*q.r*z-324*q.g*k*l*z+2160*q.b*d*l*z^2-108*d*q.g*l*z^2
    -324*k*l^2*q.r*z+3240*q.L*q.a^2*k*l*z-216*q.L*q.a*d*l*q.s*z-324*q.L*q.a*q.f*k*l*z
    +3024*q.b*k*l^2*z^2-144*q.g*k*l^2*z^2+3240*q.L*q.a^2*d*l*z^2-18*q.L*d*q.f^2*l*z^2
    -108*q.L*q.f*k*l^2*q.s*z-54*k*l^3*q.r*z^2+1512*q.L*q.a*q.f*k*l^2*z^2-108*q.L*q.f^2*k*l^2*z^2
    -108*q.L*k*l^3*q.s^2*z+648*q.b*k*l^3*z^3-36*q.g*k*l^3*z^3+1728*q.L*q.a*k*l^3*q.s*z^2
    -108*q.L*q.f*k*l^3*q.s*z^2-5832*q.L*q.a^2*k*l^3*z^3+756*q.L*q.a*q.f*k*l^3*z^3-24*q.L*q.f^2*k*l^3*z^3

def roof10 (q : Point R) (z l k d j : R) :=
    18*k*q.n-432*q.a*q.b*k+36*d*j*z+108*d*q.n*z
    +108*q.Q*q.b*d*z+12960*q.a*q.b*d*z-324*q.a*d*q.g*z-486*q.a*k*l*q.r
    -324*q.b*d*q.f*z-486*q.b*k*l*q.s+81*j*k*l*z+216*k*l*q.n*z
    +324*q.Q*q.b*k*l*z+36*q.Q*d*l*q.r*z+108*q.Z*d*l*q.r*z-54*q.Z*q.g*k*l*z
    +37584*q.a*q.b*k*l*z+1080*q.a*d*l*q.r*z-972*q.a*q.g*k*l*z+1080*q.b*d*l*q.s*z
    -972*q.b*q.f*k*l*z-72*d*q.f*l*q.r*z-72*d*q.g*l*q.s*z-54*d*j*l*z^2
    -90*d*l*q.n*z^2-216*k*l^2*q.r*q.s+2160*q.L*q.a^3*d*z+2160*q.P*q.b^3*d*z
    -486*q.Q*q.b*d*l*z^2+36*q.Q*d*q.g*l*z^2+108*q.Q*k*l^2*q.r*z-32400*q.a*q.b*d*l*z^2
    +1836*q.a*d*q.g*l*z^2+5508*q.a*k*l^2*q.r*z+1836*q.b*d*q.f*l*z^2+5508*q.b*k*l^2*q.s*z
    -108*d*q.f*q.g*l*z^2-324*q.f*k*l^2*q.r*z-324*q.g*k*l^2*q.s*z-126*j*k*l^2*z^2
    -180*k*l^2*q.n*z^2+12960*q.L*q.a^3*k*l*z+540*q.L*q.a^2*d*l*q.s*z-486*q.L*q.a^2*q.f*k*l*z
    +12960*q.P*q.b^3*k*l*z+540*q.P*q.b^2*d*l*q.r*z-486*q.P*q.b^2*q.g*k*l*z-1512*q.Q*q.b*k*l^2*z^2
    +108*q.Q*q.g*k*l^2*z^2+2160*q.Z*q.b*k*l^2*z^2-108*q.Z*q.g*k*l^2*z^2-107136*q.a*q.b*k*l^2*z^2
    +6048*q.a*q.g*k*l^2*z^2+6048*q.b*q.f*k*l^2*z^2-324*q.f*q.g*k*l^2*z^2+324*k*l^3*q.r*q.s*z
    -20520*q.L*q.a^3*d*l*z^2+2160*q.L*q.a^2*d*q.f*l*z^2+6480*q.L*q.a^2*k*l^2*q.s*z-54*q.L*q.a*d*q.f^2*l*z^2
    -324*q.L*q.a*q.f*k*l^2*q.s*z-20520*q.P*q.b^3*d*l*z^2+2160*q.P*q.b^2*d*q.g*l*z^2+6480*q.P*q.b^2*k*l^2*q.r*z
    -54*q.P*q.b*d*q.g^2*l*z^2-324*q.P*q.b*q.g*k*l^2*q.r*z-18*q.Q*k*l^3*q.r*z^2+216*q.Z*k*l^3*q.r*z^2
    -3186*q.a*k*l^3*q.r*z^2-3186*q.b*k*l^3*q.s*z^2+252*q.f*k*l^3*q.r*z^2+252*q.g*k*l^3*q.s*z^2
    -9*j*k*l^3*z^3-18*k*l^3*q.n*z^3-105840*q.L*q.a^3*k*l^2*z^2+11988*q.L*q.a^2*q.f*k*l^2*z^2
    -324*q.L*q.a*q.f^2*k*l^2*z^2+540*q.L*q.a*k*l^3*q.s^2*z-36*q.L*q.f*k*l^3*q.s^2*z-105840*q.P*q.b^3*k*l^2*z^2
    +11988*q.P*q.b^2*q.g*k*l^2*z^2-324*q.P*q.b*q.g^2*k*l^2*z^2+540*q.P*q.b*k*l^3*q.r^2*z-36*q.P*q.g*k*l^3*q.r^2*z
    +216*q.Q*q.b*k*l^3*z^3-18*q.Q*q.g*k*l^3*z^3-1728*q.Z*q.b*k*l^3*z^3+126*q.Z*q.g*k*l^3*z^3
    +27648*q.a*q.b*k*l^3*z^3-2268*q.a*q.g*k*l^3*z^3-2268*q.b*q.f*k*l^3*z^3+180*q.f*q.g*k*l^3*z^3
    -15120*q.L*q.a^2*k*l^3*q.s*z^2+1836*q.L*q.a*q.f*k*l^3*q.s*z^2-54*q.L*q.f^2*k*l^3*q.s*z^2-15120*q.P*q.b^2*k*l^3*q.r*z^2
    +1836*q.P*q.b*q.g*k*l^3*q.r*z^2-54*q.P*q.g^2*k*l^3*q.r*z^2+92880*q.L*q.a^3*k*l^3*z^3-17226*q.L*q.a^2*q.f*k*l^3*z^3
    +1008*q.L*q.a*q.f^2*k*l^3*z^3-18*q.L*q.f^3*k*l^3*z^3+92880*q.P*q.b^3*k*l^3*z^3-17226*q.P*q.b^2*q.g*k*l^3*z^3
    +1008*q.P*q.b*q.g^2*k*l^3*z^3-18*q.P*q.g^3*k*l^3*z^3

def roof (q : Point R) (z l k d j : R) : Fin 7 → R :=
  ![roof4 q z l k d j,
    roof5 q z l k d,
    roof6 q z l k d,
    roof7 q z l k d j,
    roof8 q z l k d,
    roof9 q z l k d,
    roof10 q z l k d j]

theorem roof_map (φ : R →+* K) (q : Point R) (z l k d j : R) (i : Fin 7) :
    φ (roof q z l k d j i)=roof (move φ q) (φ z) (φ l) (φ k) (φ d) (φ j) i := by
  fin_cases i <;> simp [map_ofNat,roof,roof4,roof5,roof6,roof7,roof8,roof9,roof10,move]

#print axioms roof_map
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired

/-! The raw rows at a unit sample of each reciprocal parameter. The mixed signal times x occurs without any inverse of that signal. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {K : Type} [Field K]

def strain (q : Point K) (z l d : K) : Point K :=
  {q with t:=(z*l)⁻¹,c:=d/(z*l^2),s:=q.s/z,r:=q.r/z}

theorem roof_linear (q : Point K) (z l k d j : K) (i : Fin 7) :
    roof q z l k d j i=k*roof q z l 1 0 j i+
      d*(roof q z l 1 1 j i-roof q z l 1 0 j i) := by
  fin_cases i <;> simp [roof,roof4,roof5,roof6,roof7,roof8,roof9,roof10] <;> ring

theorem roof_read [CharZero K] (q : Point K) {z l : K} (nz : z≠0) (nl : l≠0)
    (d : K) (i : Fin 7) :
    roof q z l 1 d (q.x*(120*q.a*q.b+q.n)) i=
      54*(z*l)^exponent i*raw (strain q z l d) (bottom i) := by
  fin_cases i
  · change roof4 q z l 1 d (q.x*(120*q.a*q.b+q.n))=54*(z*l)^2*h4 (strain q z l d)
    simp only [roof4,h4,strain]
    field_simp
    ring
  · change roof5 q z l 1 d=54*(z*l)^2*h5 (strain q z l d)
    simp only [roof5,h5,strain]
    field_simp
    ring
  · change roof6 q z l 1 d=54*(z*l)^2*h6 (strain q z l d)
    simp only [roof6,h6,strain]
    field_simp
    ring
  · change roof7 q z l 1 d (q.x*(120*q.a*q.b+q.n))=54*(z*l)^2*h7 (strain q z l d)
    simp only [roof7,h7,strain]
    field_simp
    ring
  · change roof8 q z l 1 d=54*(z*l)^3*h8 (strain q z l d)
    simp only [roof8,h8,strain]
    field_simp
    ring
  · change roof9 q z l 1 d=54*(z*l)^3*h9 (strain q z l d)
    simp only [roof9,h9,strain]
    field_simp
    ring
  · change roof10 q z l 1 d (q.x*(120*q.a*q.b+q.n))=54*(z*l)^3*h10 (strain q z l d)
    simp only [roof10,h10,strain]
    field_simp
    ring

#print axioms roof_linear
#print axioms roof_read
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Paired
