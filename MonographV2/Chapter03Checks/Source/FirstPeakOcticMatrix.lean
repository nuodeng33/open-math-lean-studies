import FirstPeakOcticAxis

/-! Eight homogeneous equations on the enlarged even direction and three on the odd triple. Both auxiliary columns are displayed. The variables v and u are homogeneous coordinates for the constant in the second divisor. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

structure Matrix (x t c v u a f s b g r n P Q : K) : Prop where
  row0 : -120*a*b+2*f*g/3-120*a*b*x-20*a*b*x^2-n-x*n
    -x^2*n/6-40*b^3*P-20*b^3*x*P-2*b*Q-b*x*Q=0
  row1 : -40*a*v+2*f*v-60*a*x*v+5*f*x*v-40*a*x^2*v+5*f*x^2*v/3
    -8*a*x^3*v+f*u-x*s*v-60*b^2*P*v+g^2*P*v/3-60*b^2*x*P*v
    -20*b^2*x^2*P*v-Q*v-x*Q*v-x^2*Q*v/3=0
  row2 : -40*b*v+2*g*v-60*b*x*v+5*g*x*v-40*b*x^2*v+5*g*x^2*v/3
    -8*b*x^3*v+g*u-x*r*v=0
  row3 : 600*a*b*v-34*b*f*v-34*a*g*v+2*f*g*v+480*a*b*x*v-25*b*f*x*v
    -25*a*g*x*v+4*f*g*x*v/3+200*a*b*x^2*v-25*b*f*x^2*v/3-25*a*g*x^2*v/3+40*a*b*x^3*v
    -120*a*b*u+3*b*f*u+3*a*g*u-60*a*b*x*u+5*b*x*s*v+5*a*x*r*v
    +5*n*v/3-x*n*v-5*x^2*n*v/3-x^3*n*v/3-u*n-x*u*n/2
    +380*b^3*P*v-40*b^2*g*P*v+b*g^2*P*v+300*b^3*x*P*v-20*b^2*g*x*P*v+100*b^3*x^2*P*v
    -20*b^3*u*P+9*b*Q*v-2*g*Q*v/3+5*b*x*Q*v-g*x*Q*v/3+5*b*x^2*Q*v/3
    -b*u*Q=0
  row4 : -240*a*b+40*b*f/3+40*a*g/3-2*f*g/3-80*a*b*x+120*a*b*t
    -2*f*g*t/3-40*a*b*x*c+2*s*r-2*n/3-2*x*n/3+t*n
    -x*c*n/3-200*b^3*P+20*b^2*g*P-g^3*P/27+40*b^3*t*P-14*b*Q/3
    +g*Q/3+2*b*t*Q=0
  row5 : -32*a+7*f/3+40*a*t-2*f*t-f*t^2+4*s
    +2*c*s-120*b^2*P+40*b*g*P/3-g^2*P/3+60*b^2*t*P-g^2*t*P/3
    +r^2*P-2*Q/3+t*Q=0
  row6 : -32*b+7*g/3+40*b*t-2*g*t-g*t^2+4*r
    +2*c*r=0
  row7 : -216*a*b+14*b*f+14*a*g-8*f*g/9+20*a*b*x+28*b*f*t
    +28*a*g*t-4*f*g*t+120*a*b*x*t+120*a*b*t^2-6*b*f*t^2-6*a*g*t^2
    +60*a*b*x*t^2+120*a*b*c-2*f*g*c/3+80*a*b*x*c+32*b*s-2*g*s
    -2*g*t*s-4*b*c*s+32*a*r-2*f*r-2*f*t*r-4*a*c*r
    -4*s*r+n/3+x*n/6+4*t*n/3+x*t*n+t^2*n
    +x*t^2*n/2+c*n+2*x*c*n/3-300*b^3*P+14*b*g^2*P/3-2*g^3*P/9
    -80*b^3*t*P+40*b^2*g*t*P-2*b*g^2*t*P+20*b^3*t^2*P+40*b^3*c*P+60*b^2*r*P
    -g^2*r*P/3-2*b*r^2*P-7*b*Q+4*g*Q/9+2*g*t*Q/3+b*t^2*Q
    +2*b*c*Q+r*Q=0
  row8 : 12*a-2*f/3+56*a*t-8*f*t/3+36*a*t^2-6*f*t^2
    -8*a*t^3+40*a*c-2*f*c-2*f*t*c-s-6*t*s
    -3*t^2*s-4*c*s-108*b^2*P+14*b*g*P-4*g^2*P/9+28*b*g*t*P
    -2*g^2*t*P+60*b^2*t^2*P-6*b*g*t^2*P+60*b^2*c*P-g^2*c*P/3+32*b*r*P
    -2*g*r*P-2*g*t*r*P-4*b*c*r*P-2*r^2*P+Q/3+4*t*Q/3
    +t^2*Q+c*Q=0
  row9 : 12*b-2*g/3+56*b*t-8*g*t/3+36*b*t^2-6*g*t^2
    -8*b*t^3+40*b*c-2*g*c-2*g*t*c-r-6*t*r
    -3*t^2*r-4*c*r=0
  row10 : 512*a*b-42*b*f-42*a*g+10*f*g/3-20*a*b*x-1984*a*b*t
    +112*b*f*t+112*a*g*t-6*f*g*t-280*a*b*x*t+696*a*b*t^2-18*b*f*t^2
    -18*a*g*t^2+180*a*b*x*t^2-8*a*b*t^3-600*a*b*c+34*b*f*c+34*a*g*c
    -2*f*g*c-120*a*b*x*c+240*a*b*t*c-6*b*f*t*c-6*a*g*t*c+80*a*b*x*t*c
    -59*b*s+14*g*s/3+102*b*t*s-6*g*t*s-9*b*t^2*s+20*b*c*s
    -4*g*c*s/3-59*a*r+14*f*r/3+102*a*t*r-6*f*t*r-9*a*t^2*r
    +20*a*c*r-4*f*c*r/3+6*s*r-4*t*s*r-n/3-x*n/6
    -10*t*n/3-7*x*t*n/3+4*t^2*n+3*x*t^2*n/2+t^3*n/3-5*c*n/3
    -x*c*n+2*t*c*n+2*x*t*c*n/3+1720*b^3*P-319*b^2*g*P+56*b*g^2*P/3
    -g^3*P/3-1960*b^3*t*P+222*b^2*g*t*P-6*b*g^2*t*P+240*b^3*t^2*P-9*b^2*g*t^2*P
    -380*b^3*c*P+40*b^2*g*c*P-b*g^2*c*P+40*b^3*t*c*P-280*b^2*r*P+34*b*g*r*P
    -g^2*r*P+120*b^2*t*r*P-6*b*g*t*r*P+10*b^2*c*r*P+10*b*r^2*P-2*g*r^2*P/3
    +4*b*Q-g*Q/3-28*b*t*Q+2*g*t*Q+6*b*t^2*Q-9*b*c*Q
    +2*g*c*Q/3+2*b*t*c*Q-r*Q/3+2*t*r*Q+2*c*r*Q/3=0

variable {x t c v u a f s b g r n P Q : K}

theorem Matrix.zero (m : Matrix x t c v u a f s b g r n P Q) :
    -H a b n*(x^2+6*x+6)/6+2*f*g/3-(x+2)*T b P Q=0 := by
  unfold H T
  linear_combination m.row0

theorem Matrix.infinity (m : Matrix x t c 0 u a f s b g r n P Q) (hu : u≠0) :
    f=0 ∧ g=0 ∧ -x*H a b n/2-H a b n-T b P Q=0 := by
  have zf : f=0 := by apply mul_left_cancel₀ hu;linear_combination m.row1
  have zg : g=0 := by apply mul_left_cancel₀ hu;linear_combination m.row2
  refine ⟨zf,zg,?_⟩
  have q := m.row3
  rw [zf,zg] at q
  apply mul_left_cancel₀ hu
  unfold H T
  linear_combination q

theorem Matrix.direction (m : Matrix x t c v u a f s b g r n P Q) :
    (-32+40*t)*b+(7/3-2*t-t^2)*g+(4+2*c)*r=0 ∧
    (12+56*t+36*t^2-8*t^3+40*c)*b+(-2/3-8*t/3-6*t^2-2*c-2*t*c)*g+
      (-1-6*t-3*t^2-4*c)*r=0 := by
  exact ⟨by linear_combination m.row6,by linear_combination m.row9⟩

theorem Matrix.not_vertical (m : Matrix x t c v u a f s b g r n P Q)
    (t0 : (3*t+3)^2≠30) (active : Axes a f s b g r n P Q) :
    b≠0 ∨ g≠0 := by
  by_cases hb : b=0
  · right
    intro hg
    obtain ⟨h,k⟩ := m.direction
    have hr : r≠0 := by simpa [hb,hg] using active.odd
    rw [hb,hg] at h k
    exact t0 (displacement_only (c:=c) hr (by linear_combination h)
      (by linear_combination k))
  exact .inl hb

theorem Matrix.no_infinite (m : Matrix x t c 0 u a f s b g r n P Q)
    (hu : u≠0) (t0 : (3*t+3)^2≠30) (x0 : (2*x+3)^2+3≠0)
    (active : Axes a f s b g r n P Q) : False := by
  obtain ⟨zf,zg,l⟩ := m.infinity hu
  have b0 := (m.not_vertical t0 active).resolve_right (not_not.mpr zg)
  have k := m.zero
  rw [zf] at k
  have z : H a b n=0 := by
    apply mul_left_cancel₀ x0
    linear_combination 12*(k-(x+2)*l)
  have e : T b P Q=0 := by rw [z] at l;linear_combination -l
  obtain ⟨zp,zq⟩ := columns b0 active.separated e
  have zn : n= -120*a*b := by unfold H at z;linear_combination z
  have free : a≠0 ∨ s≠0 := by
    by_cases h : a=0
    · right
      have y := active.other
      simpa [h,zf,zn,zp,zq] using y
    exact .inl h
  rw [zf,zg,zp,zq,zn] at m
  apply zero_axis (t:=t) (c:=c) (r:=r) b0 free
  · linear_combination m.row4
  · linear_combination m.row5
  · linear_combination m.row6
  · linear_combination m.row7
  · linear_combination m.row8
  linear_combination m.row9

#print axioms Matrix.zero
#print axioms Matrix.infinity
#print axioms Matrix.direction
#print axioms Matrix.not_vertical
#print axioms Matrix.no_infinite
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
