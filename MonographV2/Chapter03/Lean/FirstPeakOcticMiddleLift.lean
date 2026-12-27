import FirstPeakOcticSmallEnd

/-! The next-order system at the exceptional center. The lower-weight variable is not suppressed. The result holds for arbitrary p, including the double-cancellation value. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]
namespace Middle

structure Lift (a b f s x u e h β p : K) : Prop where
  row0 : 2*f/3=0
  row2 : u-x/2=0
  row3 : -x/3-2*h/3=0
  row4 : -2*p*f/3-e/3+p^2*s=0
  row5 : -f+2*s=0
  row7 : -8*a-3*p*s-2*f+p*h=0
  row8 : -8*a+b-2*f/3-p*f-2*p*s+e/2+h*(4/3+2*p/3)=0
  row1 : f*u-x*s-x^2/3-h*x-h^2+β/3=0

variable {a b f s x u e h β p : K}

theorem lift (m : Lift a b f s x u e h β p) :
    f=0 ∧ s=0 ∧ e=0 ∧ x= -2*h ∧ u= -h ∧ a=p*h/8 ∧ b=(p-4)*h/3 ∧ β=h^2 := by
  obtain ⟨v0,v2,v3,v4,v5,v7,v8,v1⟩ := m
  have fz : f=0 := by linear_combination 3*v0/2
  have sz : s=0 := by linear_combination (v5+fz)/2
  rw [fz,sz] at v4 v7 v8 v1
  have ez : e=0 := by linear_combination -3*v4
  have xx : x= -2*h := by linear_combination -3*v3
  rw [xx] at v1
  exact ⟨fz,sz,ez,xx,by linear_combination v2+xx/2,by linear_combination -v7/8,
    by linear_combination v8-v7-ez/2,by linear_combination 3*v1⟩

theorem active_lift (m : Lift a b f s x u e h β p)
    (active : a≠0 ∨ b≠0 ∨ f≠0 ∨ s≠0 ∨ x≠0 ∨ u≠0 ∨ e≠0 ∨ h≠0 ∨ β≠0) :
    h≠0 ∧ β=h^2 ∧ β≠0 := by
  obtain ⟨az,bz,ez,ix,iu,ia,ib,v⟩ := lift m
  have hn : h≠0 := by
    intro he
    simp [az,bz,ez,ix,iu,ia,ib,v,he] at active
  exact ⟨hn,v,by rw [v];exact pow_ne_zero _ hn⟩

#print axioms lift
#print axioms active_lift
end Middle
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
