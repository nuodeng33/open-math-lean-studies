import FirstPeakOcticPairedBlowup
import FirstPeakOcticVerticalP
import FirstPeakOcticVerticalQ

/-! At either orientation some transverse entry survives. If all three principal entries vanished, the two displacement rows would force a zero velocity. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Paired

variable {q : Point K} {w : Velocity K}

def Velocity.Visible (w : Velocity K) : Prop :=
  w.x≠0 ∨ w.u≠0 ∨ w.d≠0 ∨ w.s≠0 ∨ w.r≠0

def Velocity.swap (w : Velocity K) : Velocity K := {w with s:=w.r,r:=w.s}
def Tangent (q : Point K) (w : Velocity K) : Prop := ∀ i, jump q w 0 i=0

omit [CharZero K] in
theorem Velocity.mirror_visible (v : w.Visible) : w.swap.Visible := by
  rcases v with x|u|d|s|r
  · exact .inl x
  · exact .inr (.inl u)
  · exact .inr (.inr (.inl d))
  · exact .inr (.inr (.inr (.inr s)))
  exact .inr (.inr (.inr (.inl r)))

theorem Tangent.active (t : Tangent q w) (v : w.Visible) :
    w.x≠0 ∨ w.u≠0 ∨ w.d≠0 := by
  by_contra! e
  obtain ⟨x,u,d⟩ := e
  have a : jump5 q w 0=0 := t 1
  have b : jump6 q w 0=0 := t 2
  simp only [jump5,jump6,d] at a b
  have s : w.s=0 := by linear_combination a/108
  have r : w.r=0 := by linear_combination b/108
  simp [Velocity.Visible,x,u,d,s,r] at v

omit [CharZero K] in
theorem Tangent.reflect (t : Tangent q w) (p : q.P=0) (l : q.Q=0) :
    Tangent (mirror q) w.swap := by
  intro i
  fin_cases i
  · have s : jump4 q w 0=0 := t 0
    change jump4 (mirror q) w.swap 0=0
    simp only [jump4,Velocity.swap,mirror,p,l] at s ⊢
    linear_combination s
  · have s : jump6 q w 0=0 := t 2
    change jump5 (mirror q) w.swap 0=0
    simp only [jump6,jump5,Velocity.swap,mirror] at s ⊢
    linear_combination s
  · have s : jump5 q w 0=0 := t 1
    change jump6 (mirror q) w.swap 0=0
    simp only [jump5,jump6,Velocity.swap,mirror,p,l] at s ⊢
    linear_combination s
  · have s : jump7 q w 0=0 := t 3
    change jump7 (mirror q) w.swap 0=0
    simp only [jump7,Velocity.swap,mirror,p,l] at s ⊢
    linear_combination s
  · have s : jump9 q w 0=0 := t 5
    change jump8 (mirror q) w.swap 0=0
    simp only [jump9,jump8,Velocity.swap,mirror] at s ⊢
    linear_combination s
  · have s : jump8 q w 0=0 := t 4
    change jump9 (mirror q) w.swap 0=0
    simp only [jump8,jump9,Velocity.swap,mirror,p,l] at s ⊢
    linear_combination s

variable (a : Face q) (l : q.L=0) (u : q.v=1)
include a in
theorem Face.odd_entry : q.b=(q.t+1)*q.g/20 := by
  linear_combination a.nine/20

include a l u in
theorem Face.specialize (e : Closed q) :
    rep0 q=0 ∧ rep1 q=0 ∧ rep3 q=0 ∧ q.u=2*q.t ∧ q.L=0 := by
  exact ⟨e 0,e 1,e 3,by rw [a.center.2,u,mul_one],l⟩

#print axioms Velocity.mirror_visible
#print axioms Tangent.active
#print axioms Tangent.reflect
#print axioms Face.odd_entry
#print axioms Face.specialize
end Paired
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

/-! Specialize the normalized transverse equations to the P column. Keep the case that both auxiliary coefficients vanish. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Paired

variable {q : Point K} {w : Velocity K}
set_option maxHeartbeats 14500000
theorem Tangent.exclude_P (t : Tangent q w) (v : w.Visible)
    (a : Face q) (l : q.L=0) (u : q.v=1) (e : Closed q) (h : q.Q=0) : False := by
  have g := a.units.1
  obtain ⟨e0,e1,e3,k,_⟩ := a.specialize l u e
  have nm : q.a≠0 ∨ q.f≠0 ∨ q.n/q.g≠0 ∨ q.g^2*q.P≠0 := by
    rcases a.directions.other with x|x|x|x|x|x
    · exact .inl x
    · exact .inr (.inl x)
    · exact False.elim (x a.s)
    · exact .inr (.inr (.inl (div_ne_zero x g)))
    · exact .inr (.inr (.inr (mul_ne_zero (pow_ne_zero 2 g) x)))
    exact False.elim (x h)
  apply Vertical.P.incompatible q.a q.f q.t w.x w.u w.d w.s (w.r/q.g)
    (q.n/q.g) (q.g^2*q.P) nm (t.active v)
  · unfold rep0 at e0
    rw [a.odd_entry,a.center.1,l,h] at e0
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination (norm := (field_simp;ring)) e0/54
  · unfold rep1 at e1
    rw [a.odd_entry,a.center.1,a.s,k,u,h] at e1
    linear_combination e1/54
  · unfold rep3 at e3
    rw [a.odd_entry,a.center.1,a.s,a.r,l,k,u,h] at e3
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination (norm := (field_simp;ring)) e3/54
  · have e4 : jump4 q w 0=0 := t 0
    unfold jump4 at e4
    rw [a.odd_entry,l,h] at e4
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination (norm := (field_simp;ring)) e4/54
  · have e5 : jump5 q w 0=0 := t 1
    unfold jump5 at e5
    rw [a.odd_entry,h] at e5
    linear_combination e5/54
  · have e6 : jump6 q w 0=0 := t 2
    unfold jump6 at e6
    rw [a.odd_entry,l] at e6
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination (norm := (field_simp;ring)) e6/54
  · have e7 : jump7 q w 0=0 := t 3
    unfold jump7 at e7
    rw [a.odd_entry,l,h] at e7
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination (norm := (field_simp;ring)) e7/54
  · have e8 : jump8 q w 0=0 := t 4
    unfold jump8 at e8
    rw [a.odd_entry,h] at e8
    linear_combination (norm := (field_simp;ring)) e8/54
  · have e9 : jump9 q w 0=0 := t 5
    unfold jump9 at e9
    rw [a.odd_entry,l] at e9
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination (norm := (field_simp;ring)) e9/54

#print axioms Tangent.exclude_P
end Paired
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

/-! Specialize the normalized transverse equations to the Q column. Keep the case that both auxiliary coefficients vanish. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Paired

variable {q : Point K} {w : Velocity K}
set_option maxHeartbeats 14500000
theorem Tangent.exclude_Q (t : Tangent q w) (v : w.Visible)
    (a : Face q) (l : q.L=0) (u : q.v=1) (e : Closed q) (h : q.P=0) : False := by
  have g := a.units.1
  obtain ⟨e0,e1,e3,k,_⟩ := a.specialize l u e
  have nm : q.a≠0 ∨ q.f≠0 ∨ q.n/q.g≠0 ∨ q.Q≠0 := by
    rcases a.directions.other with x|x|x|x|x|x
    · exact .inl x
    · exact .inr (.inl x)
    · exact False.elim (x a.s)
    · exact .inr (.inr (.inl (div_ne_zero x g)))
    · exact False.elim (x h)
    exact .inr (.inr (.inr x))
  apply Vertical.Q.incompatible q.a q.f q.t w.x w.u w.d w.s (w.r/q.g)
    (q.n/q.g) q.Q nm (t.active v)
  · unfold rep0 at e0
    rw [a.odd_entry,a.center.1,l,h] at e0
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination (norm := (field_simp;ring)) e0/54
  · unfold rep1 at e1
    rw [a.odd_entry,a.center.1,a.s,k,u,h] at e1
    linear_combination e1/54
  · unfold rep3 at e3
    rw [a.odd_entry,a.center.1,a.s,a.r,l,k,u,h] at e3
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination (norm := (field_simp;ring)) e3/54
  · have e4 : jump4 q w 0=0 := t 0
    unfold jump4 at e4
    rw [a.odd_entry,l,h] at e4
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination (norm := (field_simp;ring)) e4/54
  · have e5 : jump5 q w 0=0 := t 1
    unfold jump5 at e5
    rw [a.odd_entry,h] at e5
    linear_combination e5/54
  · have e6 : jump6 q w 0=0 := t 2
    unfold jump6 at e6
    rw [a.odd_entry,l] at e6
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination (norm := (field_simp;ring)) e6/54
  · have e7 : jump7 q w 0=0 := t 3
    unfold jump7 at e7
    rw [a.odd_entry,l,h] at e7
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination (norm := (field_simp;ring)) e7/54
  · have e8 : jump8 q w 0=0 := t 4
    unfold jump8 at e8
    rw [a.odd_entry,h] at e8
    linear_combination (norm := (field_simp;ring)) e8/54
  · have e9 : jump9 q w 0=0 := t 5
    unfold jump9 at e9
    rw [a.odd_entry,l] at e9
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination (norm := (field_simp;ring)) e9/54

#print axioms Tangent.exclude_Q
end Paired
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
