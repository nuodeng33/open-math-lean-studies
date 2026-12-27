import FirstPeakOcticVertical

/-! Compensated tangent system with the P column. The last mixed equation is unnecessary for the two coprime minors used here. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Vertical.P
set_option maxHeartbeats 17500000
set_option maxRecDepth 75000
variable {K : Type} [Field K] [CharZero K]
def A (t : K) := (32/45-32*t/15+8*t^2/5)
def B (t : K) := (-11*t^2/100+59*t/300-3/40-13*t^3/300+1*t^4/200)
def U (t : K) := (-3619208642525190750632372110521713775544467760404+21315415109851018649098863842656576135786098647184*t-20750911473280235229473867868199360241547479302353*t^2-99156445078957317329771129351804723318490476992611*t^3+276028048624629148139991602335229206651757948013450*t^4-238685511431083791814353874776650058331347720123342*t^5+21695954224978136621226019385316955380711360924951*t^6+64499177721874590933276944794164497390816471039067*t^7-14820343664685707181346471843814375966031841376406*t^8-9441472799583386964560368819755252772884867497130*t^9+2006836703355768523523839558484628415802547403842*t^10+521109648663931846986745181581398878366975979912*t^11)/7886478428055674073949039673724160000000
def V (t : K) := (-2010074938108478576921220359886986893028547749811-42400261476858544327564328642211802353572331434253*t+264809087660839800353126060126251960462071321659793*t^2-559979708484215760501228791379880139626237864331823*t^3+515141416758921956556007132446394659878023117823493*t^4-163213209585724822222710542889621731640767666755245*t^5-34735461033451658121281291989392037374925793374503*t^6+22074833561688338216470480234007495058135103553943*t^7+4214396004361428126812351871069199164902213194902*t^8-3051990827600266235487953053889372053729262991582*t^9+332931164424178680019309421565893727845567987166*t^10)/157729568561113481478980793474483200000000
def X0 (t : K) := (-209+590*t-390*t^2-150*t^3+75*t^4+36*t^5)/13500
def D0 (t : K) := (-260+1428*t-2745*t^2+1890*t^3+270*t^4-810*t^5+243*t^6)/121500
def X1 (t : K) := (-233+590*t-300*t^2-120*t^3-15*t^4-18*t^5)/13500
def D1 (t : K) := (-89+2464*t-8525*t^2+11080*t^3-6135*t^4+1536*t^5-171*t^6)/67500
def X2 (t : K) := (-68+228*t-213*t^2+18*t^3+27*t^4)/225
def D2 (t : K) := (-812+4260*t-5427*t^2-4512*t^3+13752*t^4-8154*t^5+567*t^6+486*t^7)/10125

theorem certificate (t : K) :
    U t*(X0 t*D1 t-X1 t*D0 t)+V t*(X0 t*D2 t-X2 t*D0 t)=1 := by
  unfold U V X0 D1 X1 D0 D2 X2
  ring

theorem incompatible (a f t x u d s r n e : K)
    (nm : a≠0 ∨ f≠0 ∨ n≠0 ∨ e≠0)
    (nz : x≠0 ∨ u≠0 ∨ d≠0)
    (r0 : (-6*a*t-6*a+2*f/3-1*n-1*t^3*e/200-3*t^2*e/200-3*t*e/200-1*e/200)=0)
    (r1 : (-3*t^2*e/20-3*t*e/10+11*e/60-40*a+2*f*t+2*f)=0)
    (r3 : (3*f/10+11*t^2*e/400-1*t*e/80-1*e/400-4*a-7*f*t/5+13*t^3*e/400+24*a*t+5*n/3+3*f*t^2/10-12*a*t^2-1*t^4*e/200-2*t*n)=0)
    (r4 : (-1*x*n/3-2*a*x*t-2*a*x+6*a*t^2*d-6*a*t*d+1*t^4*d*e/200-1*t^3*d*e/100-1*t^2*d*e/100+3*t*d*e/100+4*a*d/3-13*d*e/1080-2*d*n/3+1*t*d*n)=0)
    (r5 : (2*s+40*a*t*d+3*t^3*d*e/20-7*t*d*e/60+1*d*e/30+7*f*d/3-32*a*d-1*f*t^2*d-2*f*t*d)=0)
    (r6 : (2*r+1*t^2*d-8*t*d/5+11*d/15)=0)
    (r7 : (-1*x*n/3-2*a*x*t-2*a*x-1*x*t^3*e/400-3*x*t^2*e/400-3*x*t*e/400-1*x*e/400-1*t*s/5-1*s/5-4*a*r-1*t^4*d*e/400+1*t^3*d*e/25-1*t^2*d*e/25+133*t*d*e/1200+1*t^2*d*n-19*f*t*d/10+86*a*t*d/5+11*f*t^2*d/10+6*a*t^3*d-17*f*d/90+16*a*d/5-19*d*e/720-3*f*t^3*d/10+1*t^5*d*e/400+4*t*d*n/3+1*d*n/3)=0)
    (r8 : (-60*a*x-3*x*t^2*e/20-3*x*t*e/10-3*x*e/20+5*f*x+1*f*u-4*s-1*t*r*e/5-1*r*e/5-8*f*t*d/3+56*a*t*d-6*f*t^2*d-11*t*d*e/25+49*t^2*d*e/50+36*a*t^2*d+3*t^4*d*e/20-13*d*e/900-2*f*d/3+12*a*d-8*a*t^3*d)=0)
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
    have k : f*((-2)/9*x+(-8+24*t-18*t^2)/45*d)+e*((1+3*t+3*t^2+1*t^3)/600*x+(17-45*t+27*t^2+9*t^3)/1080*d)=0 := by
      linear_combination (-1*x/3-2*d/3+1*t*d)*r0+(-1*t*d/5+2*d/15)*r1+(1)*r4
    have z := combine line fl k
    unfold A B at z
    unfold X0 D0
    linear_combination z
  have q1 : X1 t*x+D1 t*d=0 := by
    have k : f*((-2)/9*x+(54-172*t+294*t^2-180*t^3)/225*d)+e*((-1-3*t-3*t^2-1*t^3)/1200*x+(-163+701*t-914*t^2+362*t^3+125*t^4-15*t^5)/6000*d)=0 := by
      linear_combination (-1*x/3+1*t^2*d+4*t*d/3+1*d/3)*r0+(-1*t^2*d/5+3*t*d/25-1*d/75)*r1+(1*t/10+1/10)*r5+(2*a)*r6+(1)*r7
    have z := combine line fl k
    unfold A B at z
    unfold X1 D1
    linear_combination z
  have q2 : X2 t*x+D2 t*d=0 := by
    have k : f*((0:K)*x+(0:K)*d)+e*((-17+6*t+3*t^2)/40*x+(-203+456*t+468*t^2-750*t^3+135*t^4+54*t^5)/1800*d)=0 := by
      linear_combination (-3*x/2+17*t*d/5-13*d/10+9*t^2*d/10-1*t^3*d/5)*r1+(2)*r5+(1*t*e/10+1*e/10-2*f)*r6+(1)*r8+(-1*f)*r9
    have z := combine line fl k
    unfold A B at z
    unfold X2 D2
    linear_combination z
  exact independent q0 q1 q2 xr (certificate t)

#print axioms certificate
#print axioms incompatible
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Vertical.P
