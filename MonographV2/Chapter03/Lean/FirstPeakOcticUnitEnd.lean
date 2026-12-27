import FirstPeakOcticSmallEnd

/-! The same projective system on the unit face of the scaled constant. The equations force a double root before the two high rows give a scalar contradiction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]
/-- The nontrivial branch forces the repeated root 6*q + 1 = 0. -/
theorem quartic_split {q a H T : K} (hq : q ≠ 0)
    (h₁ : (H+T)*q + 64*a + q^2*(H+2*T) - 32*a/3 = 0)
    (h₂ : H/3 + 2*q*(H+T) = 0)
    (hd : H = 0 ∨ q^2*(H+2*T) = 32*a/3) :
    (a = 0 ∧ H = 0 ∧ T = 0) ∨ (6*q+1 = 0 ∧ H = 384*a ∧ T = 0) := by
  rcases hd with hh | he
  · left
    have ht : T = 0 := by
      apply mul_left_cancel₀ hq
      linear_combination h₂/2 - (q + 1/6)*hh
    refine ⟨?_, hh, ht⟩
    rw [hh, ht] at h₁
    linear_combination 3*h₁/160
  · have hs : q*(H+T) = -64*a := by linear_combination h₁ - he
    have hh : H = 384*a := by linear_combination 3*h₂ - 6*hs
    have hp : a*(6*q+1)^2 = 0 := by
      linear_combination 3*(2*q*hs - q^2*hh - he)/32
    rcases mul_eq_zero.mp hp with ha | hr
    · left
      have hz : H = 0 := by rw [hh, ha, mul_zero]
      refine ⟨ha, hz, ?_⟩
      apply mul_left_cancel₀ hq
      linear_combination hs - q*hz - 64*ha
    · have hn : 6*q+1 = 0 := Classical.byContradiction fun h => pow_ne_zero 2 h hr
      refine Or.inr ⟨hn, hh, ?_⟩
      apply mul_left_cancel₀ hq
      linear_combination hs - q*hh - 64*a*hn


theorem unit {a b f g s r d n P Q η : K}
    (active : Axes a f s b g r n P Q)
    (early : Head a f b g n η P Q) (hd : d≠0)
    (row4 : -η*d/3=0)
    (row5 : -f+2*d*s=0)
    (row6 : -g+2*d*r=0)
    (row7 : H a b n+η/2-6*(a*g+b*f)+T b P Q+
      d*(H a b n+2*η/3-4*(a*r+b*s)-2*f*g/3+2*T b P Q)=0)
    (row8 : -8*a-2*d*f=0)
    (row9 : -8*b-2*d*g=0)
    (row10 : -8*a*b+n/3+d*(2*H a b n+2*η/3-6*(a*g+b*f)+2*T b P Q)=0)
    (high : H a b n≠0 → P=0 → Q=0 →
      g=0 ∨ ∃ u : K, -40*b+(u+2)*g=0 ∧
        600*a*b-120*a*b*u+(a*g+b*f)*(3*u-34)+2*f*g+(-u+5/3)*n=0) :
    False := by
  have ef : d*f= -4*a := by linear_combination -row8/2
  have eg : d*g= -4*b := by linear_combination -row9/2
  have es : d^2*s= -2*a := by linear_combination (d*row5+ef)/2
  have er : d^2*r= -2*b := by linear_combination (d*row6+eg)/2
  have eo : η=0 := by
    apply mul_right_cancel₀ hd
    linear_combination -3*row4
  have hb : b≠0 := by
    intro z
    have zg : g=0 := by apply mul_left_cancel₀ hd;linear_combination eg-4*z
    have zr : r=0 := by apply mul_left_cancel₀ (pow_ne_zero 2 hd);linear_combination er-2*z
    have h := active.odd
    simp [z,zg,zr] at h
  have l : d*(a*g+b*f)= -8*(a*b) := by linear_combination a*eg+b*ef
  have m : d^2*(a*r+b*s)= -4*(a*b) := by linear_combination a*er+b*es
  have t : d^2*(f*g)=16*(a*b) := by linear_combination d*f*eg-4*b*ef
  rw [eo] at row7 row10
  have h1 : (H a b n+T b P Q)*d+64*(a*b)+d^2*(H a b n+2*T b P Q)-32*(a*b)/3=0 := by
    linear_combination d*row7+6*l+4*m+2*t/3
  have h2 : H a b n/3+2*d*(H a b n+T b P Q)=0 := by
    unfold H at row10 ⊢
    linear_combination row10+6*l
  have split : H a b n=0 ∨ d^2*(H a b n+2*T b P Q)=32*(a*b)/3 := by
    rcases early with ⟨x,hx,k⟩|⟨hh,_⟩
    · rcases mul_eq_zero.mp (hx.symm.trans eo) with ex|hh
      · rw [ex] at k
        exact .inr (by linear_combination -d^2*k+2*t/3)
      exact .inl hh
    exact .inl hh

  have closure : a*b=0 → H a b n=0 → T b P Q=0 → False := by
    intro z v t0
    have az := (mul_eq_zero.mp z).resolve_right hb
    have fz : f=0 := by apply mul_left_cancel₀ hd;linear_combination ef-4*az
    have sz : s=0 := by apply mul_left_cancel₀ (pow_ne_zero 2 hd);linear_combination es-2*az
    have nz : n=0 := by simpa [H,az] using v
    obtain ⟨pz,qz⟩ := columns hb active.separated t0
    have h := active.other
    simp [az,fz,sz,nz,pz,qz] at h
  rcases quartic_split hd h1 h2 split with ⟨z,u,v⟩|⟨j,k,t0⟩
  · exact closure z u v
  by_cases z : a*b=0
  · exact closure z (by rw [k,z,mul_zero]) t0
  have hh : H a b n≠0 := by rw [k];exact mul_ne_zero (by norm_num) z
  have ep : f=24*a := by linear_combination f*j-6*ef
  have eg' : g=24*b := by linear_combination g*j-6*eg
  have en : n=264*(a*b) := by unfold H at k;linear_combination k
  obtain ⟨zp,zq⟩ := columns hb active.separated t0
  rcases high hh zp zq with d0|⟨u,h0,h3⟩
  · exact mul_ne_zero (by norm_num) hb (eg'.symm.trans d0)
  rw [eg'] at h0
  have hu : u= -1/3 := by apply mul_left_cancel₀ hb;linear_combination h0/24
  rw [hu,en,ep,eg'] at h3
  apply z
  linear_combination h3/640

#print axioms quartic_split
#print axioms unit
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
