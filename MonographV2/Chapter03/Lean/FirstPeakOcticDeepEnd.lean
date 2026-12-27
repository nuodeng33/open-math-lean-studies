import FirstPeakOcticSmallEnd

/-! On the large-constant face both direction triples must be unforced. The leading high rows alone then force a cubic on the finite chart and rule out the infinite chart. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

theorem deep_face {a b f g s r n P Q η : K}
    (active : Axes a f s b g r n P Q)
    (row4 : -η/3=0)
    (row5 : 2*s=0)
    (row6 : 2*r=0)
    (row7 : H a b n+2*η/3-4*(a*r+b*s)-2*f*g/3+2*T b P Q=0)
    (row8 : -2*f=0)
    (row9 : -2*g=0)
    (row10 : 2*H a b n+2*η/3-6*(a*g+b*f)+2*T b P Q=0) :
    b≠0 ∧ a≠0 ∧ f=0 ∧ g=0 ∧ r=0 ∧ s=0 ∧ η=0 ∧ P=0 ∧ Q=0 ∧ n= -120*a*b := by
  have zh : η=0 := by linear_combination -3*row4
  have zs : s=0 := by linear_combination row5/2
  have zr : r=0 := by linear_combination row6/2
  have zf : f=0 := by linear_combination -row8/2
  have zg : g=0 := by linear_combination -row9/2
  have hb : b≠0 := by simpa [zr,zg] using active.odd
  rw [zh,zs,zr,zf,zg] at row7
  rw [zh,zf,zg] at row10
  have t : T b P Q=0 := by linear_combination row7-row10/2
  have h : H a b n=0 := by linear_combination row10-row7
  have zn : n= -120*a*b := by unfold H at h;linear_combination h
  obtain ⟨zp,zq⟩ := columns hb active.separated t
  refine ⟨hb,?_,zf,zg,zr,zs,zh,zp,zq,zn⟩
  intro z
  have r := active.other
  simp [zn,z,zf,zs,zp,zq] at r

theorem slow_gap {h d f j : K} (h0 : h≠0)
    (a : f=20*h-4*d) (b : j= -200*h-24*d) (cross : j=6*f) : False := by
  apply h0
  linear_combination (b-cross-6*a)/320

theorem fast_gap {x v h : K}
    (a : -(8*x^3+40*x^2+60*x+40)-4*v=0)
    (b : 10*(8*x^3+40*x^2+60*x+40)-24*v=0)
    (e : 64+x*h=0) (d : 64-2*h-32/3=0) : False := by
  have t : 2*x^3+10*x^2+15*x+10=0 := by linear_combination (b-6*a)/64
  have m : h=80/3 := by linear_combination -d/2
  rw [m] at e
  have k : x= -12/5 := by linear_combination 3*e/80
  rw [k] at t
  norm_num at t

theorem fast_pole {v : K} (a : -8-4*v=0) (b : 80-24*v=0) : False := by
  have t : (128:K)=0 := by linear_combination b-6*a
  norm_num at t

#print axioms deep_face
#print axioms slow_gap
#print axioms fast_gap
#print axioms fast_pole
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
