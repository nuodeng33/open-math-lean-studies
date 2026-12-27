import SixthBranchShift

/-! Equivariance of all eleven rows. The scale of the sixth quotient
term changes when the reciprocal parameter is used. -/
namespace MF25.ReflectionSixthPacket.Dilation
open Polynomial MultiplicationBudget MultiplicationBudget.OrderedB MultiplicationBudget.BRowBridge
open Source
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
variable {E : Type} [Field E] {ρ : E} (hρ : ρ≠0)

def stretch (ρ : E) (d : Division E) : Division E :=
  ⟨scale ρ 32 d.Y,scale ρ 12 d.T,ρ^6*d.F,ρ^7*d.G,ρ^8*d.t,
    ρ^12*d.c,ρ^10*d.s,ρ^11*d.r,ρ^9*d.P⟩

structure Good (d : Division E) : Prop where
  y : Centered d.Y 32
  t : Centered d.T 12

include hρ
variable {d : Division E} (h : Good d)
include h

theorem v_scale : (stretch ρ d).V=scale ρ 8 d.V := (big hρ h.t).1
theorem w_scale : (stretch ρ d).W=scale ρ 4 d.W := (small hρ h.y h.t).1
theorem l_scale : (stretch ρ d).L=scale ρ 12 d.L := (small hρ h.y h.t).2

theorem denominator : (stretch ρ d).D=scale ρ 12 d.D := by
  rw [Division.D,w_scale hρ h]
  exact d_scale hρ d.T d.W d.t d.c d.s d.r

theorem quot_rem : (stretch ρ d).Q=scale ρ 20 d.Q ∧
    (stretch ρ d).Remainder=scale ρ 32 d.Remainder := by
  rw [Division.Q,Division.Remainder,denominator hρ h]
  have hd : Centered d.D 12 := dFactor_center h.t (w_top h.y h.t) _ _ _ _
  exact division hρ hd (by decide) 20 d.Y

theorem projected (j : ℕ) (hj : j≤32) :
    (stretch ρ d).projected j=ρ^(32-j)*d.projected j := by
  rw [Division.projected,(quot_rem hρ h).2,v_scale hρ h,
    exact_slot hρ 32 j hj,exact_slot hρ 32 8 (by decide),Division.projected]
  by_cases h8 : j≤8
  · rw [exact_slot hρ 8 j h8,show 32-j=24+(8-j) by omega,pow_add]
    ring
  · have hv : Centered d.V 8 := v_top h.y h.t
    rw [coeff_eq_zero_above (bound ρ 8 d.V) (by rw [hv.degree];omega),
      coeff_eq_zero_above hv.degree.le (by omega),mul_zero,sub_zero,mul_zero,sub_zero]

theorem J_scale : (stretch ρ d).J=ρ^9*d.J := by
  rw [Division.J,Division.k,Division.l,w_scale hρ h,l_scale hρ h,
    exact_slot hρ 12 3 (by decide),exact_slot hρ 4 2 (by decide),
    exact_slot hρ 4 1 (by decide)]
  change _ - _ * (ρ^7*d.G) - _ * (ρ^6*d.F) = _
  unfold Division.J Division.k Division.l
  ring

theorem N_scale : (stretch ρ d).N=ρ^13*d.N := by
  rw [Division.N,v_scale hρ h,exact_slot hρ 8 4 (by decide)]
  change _ * (ρ^9*d.P) - (pOf (scale ρ 32 d.Y) (scale ρ 12 d.T)).coeff 7 = _
  rw [(big hρ h.t).2,exact_slot hρ 20 7 (by decide),Division.N]
  ring

omit h in
theorem shifts {V : E[X]} (hv : Centered V 8) (Q U : E[X]) :
    let q := scale ρ 20 Q
    let a := scale ρ 8 V
    let b := scale ρ 4 U
    shiftR0 q a=scale ρ 20 (shiftR0 Q V) ∧
    shiftR1 q a b=scale ρ 16 (shiftR1 Q V U) ∧
    shiftR2 q a b=scale ρ 12 (shiftR2 Q V U) ∧
    shiftR3 q a b=scale ρ 8 (shiftR3 Q V U) := by
  let q := scale ρ 20 Q
  let a := scale ρ 8 V
  let b := scale ρ 4 U
  have r₀ : shiftH0 q a=scale ρ 12 (shiftH0 Q V) ∧
      shiftR0 q a=scale ρ 20 (shiftR0 Q V) := division hρ hv (by decide) 12 Q
  have r₁ : shiftH1 q a b=scale ρ 8 (shiftH1 Q V U) ∧
      shiftR1 q a b=scale ρ 16 (shiftR1 Q V U) := by
    rw [shiftH1,shiftR1,r₀.1,show b=scale ρ 4 U from rfl,←mul]
    exact division hρ hv (by decide) 8 _
  have r₂ : shiftH2 q a b=scale ρ 4 (shiftH2 Q V U) ∧
      shiftR2 q a b=scale ρ 12 (shiftR2 Q V U) := by
    rw [shiftH2,shiftR2,r₁.1,show b=scale ρ 4 U from rfl,←mul]
    exact division hρ hv (by decide) 4 _
  have r₃ : shiftR3 q a b=scale ρ 8 (shiftR3 Q V U) := by
    rw [shiftR3,r₂.1,show b=scale ρ 4 U from rfl,←mul]
    exact (division hρ hv (by decide) 0 _).2
  exact ⟨r₀.2,r₁.2,r₂.2,r₃⟩

theorem reversed (e : E) (j : ℕ) (hj : j≤8) :
    (stretch ρ d).rev e j=ρ^(8-j)*d.rev (ρ^4*e) j := by
  have hv : Centered d.V 8 := v_top h.y h.t
  obtain ⟨r₀,r₁,r₂,r₃⟩ := shifts hρ hv d.Q (wbar d.V d.W)
  dsimp only [Division.rev]
  rw [(quot_rem hρ h).1,v_scale hρ h,w_scale hρ h,wbar_scale hρ,r₀,r₁,r₂,r₃]
  rw [exact_slot hρ 20 j (by omega),exact_slot hρ 16 j (by omega),
    exact_slot hρ 12 j (by omega),exact_slot hρ 8 j hj]
  rw [show 20-j=12+(8-j) by omega,show 16-j=8+(8-j) by omega,show 12-j=4+(8-j) by omega]
  simp only [pow_add]
  ring

theorem raw_equiv (e : E) :
    (stretch ρ d).raw e ↔ d.raw (ρ^4*e) := by
  have h₀ : (stretch ρ d).H=ρ^5*d.H := fifth hρ h.y h.t
  have h₁ : (stretch ρ d).H-e*(stretch ρ d).P=ρ^5*(d.H-ρ^4*e*d.P) := by
    rw [h₀]
    change _ - e*(ρ^9*d.P) = _
    ring
  have h₂ : (stretch ρ d).J-e*(stretch ρ d).N=ρ^9*(d.J-ρ^4*e*d.N) := by
    rw [J_scale hρ h,N_scale hρ h]
    ring
  have h₃ : (stretch ρ d).F*(stretch ρ d).rev e 5-(stretch ρ d).G*(stretch ρ d).rev e 6 =
      ρ^9*(d.F*d.rev (ρ^4*e) 5-d.G*d.rev (ρ^4*e) 6) := by
    rw [reversed hρ h e 5 (by decide),reversed hρ h e 6 (by decide)]
    change (ρ^6*d.F)*_ - (ρ^7*d.G)*_ = _
    ring
  have h₄ : (stretch ρ d).F*(stretch ρ d).rev e 3-
      ((stretch ρ d).L.coeff 3-(stretch ρ d).P)*(stretch ρ d).rev e 6 =
      ρ^11*(d.F*d.rev (ρ^4*e) 3-(d.L.coeff 3-d.P)*d.rev (ρ^4*e) 6) := by
    rw [reversed hρ h e 3 (by decide),reversed hρ h e 6 (by decide),l_scale hρ h,
      exact_slot hρ 12 3 (by decide)]
    change (ρ^6*d.F)*_ - (_-ρ^9*d.P)*_=_
    ring
  have hn (n : ℕ) (r : E) : ρ^n*r=0 ↔ r=0 := mul_eq_zero_iff_left (pow_ne_zero _ hρ)
  rw [Division.raw,Division.raw,h₁,h₂,h₃,h₄,projected hρ h 11 (by decide),
    projected hρ h 10 (by decide),projected hρ h 9 (by decide),projected hρ h 7 (by decide),
    projected hρ h 6 (by decide),projected hρ h 5 (by decide),projected hρ h 3 (by decide)]
  simp only [hn]

omit h in
theorem actual [CharZero E] {Y : E[X]} (hy : Centered Y 32) (w : RowInput E) (e P : E) :
    equations (scale ρ 32 Y) (scaledInputs ρ w) e (ρ^9*P)=0 ↔ equations Y w (ρ^4*e) P=0 := by
  let d := input Y (prefixT Y w P) w P
  have g : Good d := ⟨hy,prefix_top Y w P⟩
  rw [equations,section_prefix hρ hy,equations,Division.vector_iff,Division.vector_iff]
  exact raw_equiv hρ g e

omit h in
theorem physical [CharZero E] {Y : E[X]} (hy : Centered Y 32) (g : E)
    (a : Chart.Normal E) (he : a.e≠0) :
    Constant.normalizedEleven Y g (ρ^2) a ↔
      equations (scale ρ 32 Y) (scaledInputs ρ (Constant.rowInput g (ρ^2) a)) a.e
        (ρ^9*(Chart.recover g (ρ^2) a).P)=0 := by
  rw [affine_iff hy g _ _ (pow_ne_zero 2 hρ) he,actual hρ hy,show (ρ^2)^2=ρ^4 by ring]

#print axioms quot_rem
#print axioms projected
#print axioms reversed
#print axioms raw_equiv
#print axioms actual
#print axioms physical
end
end MF25.ReflectionSixthPacket.Dilation
