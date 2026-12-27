import FirstPeakOcticVertical

/-! Compensated tangent system with the Q column. The last mixed equation is unnecessary for the two coprime minors used here. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Vertical.Q
set_option maxHeartbeats 17500000
set_option maxRecDepth 75000
variable {K : Type} [Field K] [CharZero K]
def A (t : K) := (32/45-32*t/15+8*t^2/5)
def B (t : K) := (-1/30-4*t/15+1*t^2/10)
def U (t : K) := (-6416427807849515118636168+22041437352706459455245172*t-116724810618590662921059198*t^2+204336239810922645313872951*t^3-178251669328028653639883286*t^4+78523128976067779514851728*t^5+10277963052489451512428166*t^6-16397397239702258596976712*t^7)/3650139155097575200000
def V (t : K) := (-51060100375429089679931418-80983169287125270569917893*t+536269264259485631607436860*t^2-592862983862818406904462915*t^3+72917010976936245875959410*t^4+133684114162701732451415712*t^5-31428344709429328977538698*t^6)/73002783101951504000000
def X0 (t : K) := (11-72*t+3*t^2+36*t^3)/675
def D0 (t : K) := (12-52*t+87*t^2-72*t^3+27*t^4)/675
def X1 (t : K) := (-13-24*t+21*t^2-18*t^3)/675
def D1 (t : K) := (137+678*t-2268*t^2+2178*t^3-513*t^4)/10125
def X2 (t : K) := (16-48*t+36*t^2)/45
def D2 (t : K) := (144-464*t+468*t^2-120*t^3-180*t^4+216*t^5)/675

theorem certificate (t : K) :
    U t*(X0 t*D1 t-X1 t*D0 t)+V t*(X0 t*D2 t-X2 t*D0 t)=1 := by
  unfold U V X0 D1 X1 D0 D2 X2
  ring

theorem incompatible (a f t x u d s r n e : K)
    (nm : a≠0 ∨ f≠0 ∨ n≠0 ∨ e≠0)
    (nz : x≠0 ∨ u≠0 ∨ d≠0)
    (r0 : (-6*a*t-6*a+2*f/3-1*t*e/10-1*e/10-1*n)=0)
    (r1 : (-40*a-1*e+2*f*t+2*f)=0)
    (r3 : (-13*e/60+3*f/10-4*a+7*t*e/20-7*f*t/5+24*a*t+5*n/3+3*f*t^2/10-12*a*t^2-1*t^2*e/10-2*t*n)=0)
    (r4 : (-1*x*n/3-2*a*x*t-2*a*x+6*a*t^2*d-6*a*t*d+4*a*d/3-2*t*d*e/15+1*d*e/10-2*d*n/3+1*t*d*n+1*t^2*d*e/10)=0)
    (r5 : (2*s+40*a*t*d+7*f*d/3-32*a*d-1*f*t^2*d-2*d*e/3+1*t*d*e-2*f*t*d)=0)
    (r6 : (2*r+1*t^2*d-8*t*d/5+11*d/15)=0)
    (r7 : (-1*x*n/3-2*a*x*t-2*a*x-1*x*t*e/20-1*x*e/20-1*t*s/5-1*s/5-4*a*r+1*t^2*d*n+19*t*d*e/60-19*f*t*d/10+86*a*t*d/5+11*f*t^2*d/10+6*a*t^3*d-17*f*d/90+16*a*d/5+1*t^3*d*e/20+1*t^2*d*e/20-3*f*t^3*d/10+4*t*d*n/3+17*d*e/180+1*d*n/3)=0)
    (r8 : (-60*a*x-1*x*e+5*f*x+1*f*u-4*s-8*f*t*d/3+56*a*t*d+1*t^2*d*e-6*f*t^2*d+36*a*t^2*d-2*f*d/3+12*a*d-8*a*t^3*d+4*t*d*e/3+1*d*e/3)=0)
    (r9 : (-3*x*t+2*x+1*u-4*r+11*t*d/15-7*t^2*d/5+7*t^3*d/5-1*d/15-2*t^4*d/5)=0) : False := by
  have fl : f≠0 ∨ e≠0 := by
    by_contra! z
    obtain ⟨fz,ez⟩ := z
    rw [fz,ez] at r1 r0
    have az : a=0 := by linear_combination -r1/40
    rw [az] at r0
    have n0 : n=0 := by linear_combination -r0
    simp [az,n0,fz,ez] at nm
  have xr : x≠0 ∨ d≠0 := by
    by_contra! z
    obtain ⟨xz,dz⟩ := z
    rw [dz] at r6
    have rz : r=0 := by linear_combination r6/2
    rw [xz,dz,rz] at r9
    have uz : u=0 := by linear_combination r9
    simp [xz,uz,dz] at nz
  have line : A t*f+B t*e=0 := by
    unfold A B
    linear_combination (5/3-2*t)*r0+(-7/20+13*t/20)*r1+(1)*r3
  have q0 : X0 t*x+D0 t*d=0 := by
    have k : f*((-2)/9*x+(-8+24*t-18*t^2)/45*d)+e*((1+1*t)/30*x+(1+1*t)/30*d)=0 := by
      linear_combination (-1*x/3-2*d/3+1*t*d)*r0+(-1*t*d/5+2*d/15)*r1+(1)*r4
    have z := combine line fl k
    unfold A B at z
    unfold X0 D0
    linear_combination z
  have q1 : X1 t*x+D1 t*d=0 := by
    have k : f*((-2)/9*x+(54-172*t+294*t^2-180*t^3)/225*d)+e*((-1-1*t)/60*x+(7+57*t+105*t^2-45*t^3)/900*d)=0 := by
      linear_combination (-1*x/3+1*t^2*d+4*t*d/3+1*d/3)*r0+(-1*t^2*d/5+3*t*d/25-1*d/75)*r1+(1*t/10+1/10)*r5+(2*a)*r6+(1)*r7
    have z := combine line fl k
    unfold A B at z
    unfold X1 D1
    linear_combination z
  have q2 : X2 t*x+D2 t*d=0 := by
    have k : f*((0:K)*x+(0:K)*d)+e*((1)/2*x+(9-2*t+3*t^2+6*t^3)/30*d)=0 := by
      linear_combination (-3*x/2+17*t*d/5-13*d/10+9*t^2*d/10-1*t^3*d/5)*r1+(2)*r5+(-2*f)*r6+(1)*r8+(-1*f)*r9
    have z := combine line fl k
    unfold A B at z
    unfold X2 D2
    linear_combination z
  exact independent q0 q1 q2 xr (certificate t)

#print axioms certificate
#print axioms incompatible
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Vertical.Q
