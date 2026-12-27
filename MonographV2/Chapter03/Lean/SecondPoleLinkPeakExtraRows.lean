import SecondPoleLinkPeakExtraPivot

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Extra
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 13000
variable {K : Type} [Field K] [CharZero K]

/-- Only the difference of the quotient rows enters when X is finite. -/
def Exits (q a b f s e H : K) :=
  (H=0 ∧ e= -6*(20*b^3)) ∨
    ∃ x : K, e=x*H ∧ -H*x^2/6-20*b^3*x+2*f/3=0 ∧
      (q=1 → -8*(a-f*b)*x^3-20*b^2*x^2+1/3-x*(s-f/2)=0)

structure Rows (p q a b f s e H : K) : Prop where
  line0 : -8*b-3*p*(1/2)-2*q=0
  slot0 : -f+2*s+(-p*q/3+p^2*(1/2)^2)=0
  slot1 : -8*a-3*p*s-2*q*f+
    (-6*b*p*q-4*b*(1/2)*p*q-p*q^2/3-2*(1/2)*p^2*q)=0
  eta0 : e/2-6*(a+b*f)-4*(a*(1/2)+b*s)-2*p*(f*(1/2)+s)-2*q*f/3+
      20*b^3+(-2*b*p*q-2*b*p^2*(1/2)^2-p^2*q*(1/2)/3)=0
  high : -8*a*b+(H-120*a*b)/3-9*p*(a*(1/2)+b*s)-4*p^2*s*(1/2)+
    q*(2*e/3-6*(a+b*f)+2*(20*b^3))-4*p*q*(f*(1/2)+s)/3+
    (-9*b^2*p*q+10*b^2*p*q*(1/2)-b*p*q^2-6*b*p^2*q*(1/2)-2*p^3*q*(1/2)^2/3)=0
  last : -e*q/3-2*p*q*f/3+2*p^2*s*(1/2)-p^2*q^2/27=0

variable {p q a b f s e H : K}

theorem zero_side (h : Rows 1 0 a b f s e H) (k : Exits 0 a b f s e H) : False := by
  obtain ⟨hb,hs,ha,he,hh,hl⟩ := h
  have b0 : b= -3/16 := by linear_combination -hb/8
  have s0 : s=0 := by linear_combination hl
  have f0 : f=1/4 := by linear_combination 2*s0-hs
  rw [b0,s0,f0] at ha
  have a0 : a=0 := by linear_combination -ha/8
  rw [b0,s0,f0,a0] at he
  have e0 : e=7/512 := by linear_combination 2*he
  rw [a0,b0,f0,s0,e0] at hh
  have h0 : H=0 := by linear_combination 3*hh
  rcases k with ⟨_,u⟩|⟨x,u,_,_⟩
  · rw [b0,e0] at u
    norm_num at u
  rw [h0,e0,mul_zero] at u
  norm_num at u

theorem projected (r : Rows p 1 a b f s e H) :
    b=line p ∧ f*det p=num p ∧ s*det p=shift p ∧ a*det p=coord p ∧
      e*det p=eta p ∧ H*det p=entry p ∧ 20*b^3*det p=slope p := by
  obtain ⟨hb,hs,ha,he,hh,hl⟩ := r
  have b0 : b=line p := by unfold line;linear_combination -hb/8
  have s0 : s=p/6-p^2/8+f/2 := by linear_combination hs/2
  rw [b0,s0] at ha
  have a0 : a=5*p/24+3*p^3/64+line p*f := by
    unfold line at ha ⊢
    linear_combination -ha/8
  rw [b0,s0,a0] at he
  have e0 : e=5/8+109*p/32+135*p^2/128+263*p^3/512+(-20/3-2*p)*f := by
    unfold line at he
    linear_combination 2*he
  rw [b0,s0,a0,e0] at hh
  have h0 : H=5/8-203*p/32-1499*p^2/384-689*p^3/512-3*p^4/4+
      (40/3+8*p+3*p^2)*f := by
    unfold line at hh
    linear_combination 3*hh
  rw [s0,e0] at hl
  have f0 : f*det p=num p := by
    unfold det num
    linear_combination hl
  refine ⟨b0,f0,?_,?_,?_,?_,?_⟩
  · rw [s0]
    unfold shift det
    unfold det num at f0
    linear_combination f0/2
  · rw [a0]
    unfold coord line det
    unfold det num at f0
    linear_combination (-1/4-3*p/16)*f0
  · rw [e0]
    unfold eta det
    unfold det num at f0
    linear_combination (-20/3-2*p)*f0
  · rw [h0]
    unfold entry det
    unfold det num at f0
    linear_combination (40/3+8*p+3*p^2)*f0
  rw [b0]
  unfold slope det line
  ring

theorem eliminate (h : Rows p q a b f s e H) (rate : q=1 ∨ (q=0 ∧ p=1))
    (k : Exits q a b f s e H) : False := by
  rcases rate with rfl|⟨rfl,rfl⟩
  swap
  · exact zero_side h k
  obtain ⟨b0,n0,s0,a0,e0,h0,t0⟩ := projected h
  rcases k with ⟨u,r⟩|⟨x,u,r,l⟩
  · exact polar p (by rw [←h0,u,zero_mul]) (by rw [←e0,←t0,r];ring)
  have j : eta p=x*entry p := by rw [←e0,←h0,u,mul_assoc]
  have e1 : -(eta p)^2-6*slope p*eta p+4*num p*entry p=0 := by
    rw [←e0,←h0,←t0,←n0,u]
    linear_combination 6*H*(det p)^2*r
  have f1 := l rfl
  have e2 : -8*(coord p-num p*line p)*eta p^3-20*line p^2*det p*eta p^2*entry p+
      det p*entry p^3/3-eta p*entry p^2*(shift p-num p/2)=0 := by
    rw [j,←a0,←n0,←b0,←s0]
    linear_combination (det p)*(entry p)^3*f1
  obtain ⟨h1,h2⟩ := conditions p e1 e2
  exact coprime p h1 h2

#print axioms Exits
#print axioms Rows
#print axioms zero_side
#print axioms projected
#print axioms eliminate
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Extra
