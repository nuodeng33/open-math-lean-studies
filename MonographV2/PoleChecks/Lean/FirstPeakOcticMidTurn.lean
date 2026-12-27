import FirstPeakOcticMidApplication
import FirstPeakOcticMiddleRaw
import FirstPeakOcticMiddleLift
import FirstPeakOcticPairedWallFlip

/-! Recover the triangular low system and the homogeneous quotient obstruction from the projected integer equations. The last-row correction cancels against the sixth equation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Residual Residual.Paired
variable {K : Type} [Field K] [CharZero K] {w : Point K}

namespace Primary
def Low (w : Point K) : Prop := ∀ i : Fin 14, lowOrder i → eval w i.val=0
def High (w : Point K) : Prop := ∀ i : Fin 14, highOrder i → eval w i.val=0

theorem normalized (l : Low w) (v : w.L=0) :
    Middle.Raw w.t w.c w.P w.Q w.a w.b w.f w.g w.s w.r w.n w.v := by
  have e4 : row4 w=0 := l 4 (by unfold lowOrder;decide)
  have e5 : row5 w=0 := l 5 (by unfold lowOrder;decide)
  have e6 : row6 w=0 := l 6 (by unfold lowOrder;decide)
  have e7 : row7 w=0 := l 7 (by unfold lowOrder;decide)
  have e8 : row8 w=0 := l 8 (by unfold lowOrder;decide)
  have e9 : row9 w=0 := l 9 (by unfold lowOrder;decide)
  have e10 : row10 w=0 := l 10 (by unfold lowOrder;decide)
  constructor
  · unfold row4 at e4
    rw [v] at e4
    linear_combination e4/54
  · unfold row5 at e5
    linear_combination e5/54
  · unfold row6 at e6
    rw [v] at e6
    linear_combination e6/54
  · unfold row7 at e7
    rw [v] at e7
    unfold Residual.T
    linear_combination e7/54
  · unfold row8 at e8
    linear_combination e8/54
  · unfold row9 at e9
    rw [v] at e9
    linear_combination e9/54
  unfold row10 at e10
  unfold row6 at e6
  rw [v] at e10 e6
  unfold Residual.T
  linear_combination (e10-w.Z*w.c*w.t*e6)/54

theorem first (l : Low w) (v : w.L=0) :
    -w.v^2-6*Residual.T w.b w.P w.Q*w.v+4*w.f*w.g*Residual.H w.a w.b w.n=0 := by
  have e : row0 w=0 := l 0 (by unfold lowOrder;decide)
  unfold row0 at e
  rw [v] at e
  unfold Residual.T Residual.H
  linear_combination e/9

theorem homogeneous (e : w.v=w.x*Residual.H w.a w.b w.n) (v : w.L=0) (q : w.c=1)
    (h : High w) :
    -8*(w.a*w.g-w.f*w.b)*w.v^3-w.g*(20*w.b^2*w.P+w.Q/3)*w.v^2*Residual.H w.a w.b w.n-
      (w.g*w.s-w.f*w.r)*w.v*Residual.H w.a w.b w.n^2+w.P*w.g^3*Residual.H w.a w.b w.n^3/3=0 := by
  have a : row1 w=0 := h 1 (by unfold highOrder;decide)
  have b : row2 w=0 := h 2 (by unfold highOrder;decide)
  unfold row1 at a
  unfold row2 at b
  rw [v] at b
  rw [q] at a b
  rw [e]
  linear_combination (Residual.H w.a w.b w.n)^3*(w.g*a-w.f*b)/54

theorem quotient (l : Low w) (v : w.L=0)
    (k : w.c=1 → Residual.H w.a w.b w.n≠0 → w.v=w.x*Residual.H w.a w.b w.n ∧ High w) :
    Middle.Quotient w.c w.P w.Q w.a w.b w.f w.g w.s w.r w.n w.v := by
  have e := first l v
  refine ⟨e,?_⟩
  intro h
  by_cases t : Residual.H w.a w.b w.n=0
  · rw [t] at e
    have z : w.v*(w.v+6*Residual.T w.b w.P w.Q)=0 := by linear_combination -e
    rcases mul_eq_zero.mp z with u|u
    · right;rw [t,u];ring
    exact .inl ⟨t,(eq_neg_of_add_eq_zero_left u).trans (neg_mul _ _).symm⟩
  have a := k h t
  exact .inr (homogeneous a.1 v h a.2)

#print axioms normalized
#print axioms first
#print axioms homogeneous
#print axioms quotient
end Primary
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! The coefficient equations are invariant under interchanging the two triples after the original auxiliary columns have vanished. A missing triple annihilates both mixed entries. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Residual Residual.Paired
namespace Primary
variable {K : Type} [Field K] [CharZero K] {w : Point K}

omit [CharZero K] in
theorem flip (l : Low w) (p : w.P=0) (q : w.Q=0) (z : w.Z=0) : Low (mirror w) := by
  intro i hi
  fin_cases i
  · have y : row0 w=0 := l 0 (by unfold lowOrder;decide)
    change row0 (mirror w)=0
    simp only [row0,mirror,p,q] at y ⊢
    linear_combination y
  · norm_num [lowOrder] at hi
  · norm_num [lowOrder] at hi
  · norm_num [lowOrder] at hi
  · have y : row4 w=0 := l 4 (by unfold lowOrder;decide)
    change row4 (mirror w)=0
    simp only [row4,mirror,p] at y ⊢
    linear_combination y
  · have y : row6 w=0 := l 6 (by unfold lowOrder;decide)
    change row5 (mirror w)=0
    simp only [row5,row6,mirror] at y ⊢
    linear_combination y
  · have y : row5 w=0 := l 5 (by unfold lowOrder;decide)
    change row6 (mirror w)=0
    simp only [row6,row5,mirror,p] at y ⊢
    linear_combination y
  · have y : row7 w=0 := l 7 (by unfold lowOrder;decide)
    change row7 (mirror w)=0
    simp only [row7,mirror,p,q] at y ⊢
    linear_combination y
  · have y : row9 w=0 := l 9 (by unfold lowOrder;decide)
    change row8 (mirror w)=0
    simp only [row8,row9,mirror] at y ⊢
    linear_combination y
  · have y : row8 w=0 := l 8 (by unfold lowOrder;decide)
    change row9 (mirror w)=0
    simp only [row9,row8,mirror,p] at y ⊢
    linear_combination y
  · have y : row10 w=0 := l 10 (by unfold lowOrder;decide)
    change row10 (mirror w)=0
    simp only [row10,mirror,p,q,z] at y ⊢
    linear_combination y
  · norm_num [lowOrder] at hi
  · norm_num [lowOrder] at hi
  · norm_num [lowOrder] at hi

omit [CharZero K] in
theorem reverse_high (u : High w) (p : w.P=0) (q : w.Q=0) : High (mirror w) := by
  intro i hi
  rcases hi with h|h
  · rw [h]
    have e : row2 w=0 := u 2 (by unfold highOrder;decide)
    change row1 (mirror w)=0
    simp only [row1,row2,mirror] at e ⊢
    linear_combination e
  rw [h]
  have e : row1 w=0 := u 1 (by unfold highOrder;decide)
  change row2 (mirror w)=0
  simp only [row1,row2,mirror,p,q] at e ⊢
  linear_combination e

theorem collapse (l : Low w) (p : w.P=0) (j : w.L=0)
    (dead : (w.a=0 ∧ w.f=0 ∧ w.s=0 ∧ w.Q=0 ∧ w.Z=0) ∨
      (w.b=0 ∧ w.g=0 ∧ w.r=0)) : w.v=0 ∧ w.n=0 := by
  have t : row7 w=0 := l 7 (by unfold lowOrder;decide)
  have m : row10 w=0 := l 10 (by unfold lowOrder;decide)
  rcases dead with ⟨a,f,s,q,z⟩|⟨b,g,r⟩
  · simp only [row7,row10,p,j,a,f,s,q,z] at t m
    exact ⟨by linear_combination t/27,by linear_combination m/18-2*w.c*t/27⟩
  simp only [row7,row10,p,j,b,g,r] at t m
  exact ⟨by linear_combination t/27,by linear_combination m/18-2*w.c*t/27⟩

#print axioms flip
#print axioms reverse_high
#print axioms collapse
end Primary
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
