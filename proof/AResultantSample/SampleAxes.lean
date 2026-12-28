module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! The exact sample's two affine coordinate axes are impossible.
No determinant computation or finite-field lifting is needed here. -/
@[expose] public section
namespace MultiplicationBudget.AResultant.SampleAxes

variable {K : Type*} [Field K] [CharZero K]

def A (l : K) := l^3+6*l
def B (l : K) := -4*l^3-20*l
def Ap (l : K) := 3*l^2+6

theorem u_axis_impossible (l w : K) (hc : l^2+2=0)
    (h1 : A l+2*w^2=0) (h2 : l*A l+B l*w+Ap l*w^2=0) : False := by
  unfold A at h1
  unfold A B Ap at h2
  have h1s : 4*l+2*w^2=0 := by linear_combination h1-l*hc
  have h2s : 4*l^2-12*l*w=0 := by
    linear_combination h2-(l^2-4*l*w+3*w^2)*hc
  have hl : l ≠ 0 := by intro hz; simp [hz] at hc
  have hx : l*(3*w-l)=0 := by linear_combination (-1/4:K)*h2s
  have hw : 3*w-l=0 := (mul_eq_zero.mp hx).resolve_left hl
  have hs : 9*w^2-l^2=0 := by linear_combination (3*w+l)*hw
  have hL : 9*l-1=0 := by
    linear_combination (9/4:K)*h1s-(1/2:K)*hs-(1/2:K)*hc
  have hbad : (163:K)=0 := by linear_combination 81*hc-(9*l+1)*hL
  norm_num at hbad

theorem w_axis_impossible (l u : K) (hc : l^2+2=0)
    (h1 : A l+4*l*u-2*u^2=0)
    (h2 : l*A l+B l*u+(Ap l-2*l)*u^2+2*u^3=0) : False := by
  unfold A at h1
  unfold A B Ap at h2
  have h1s : 4*l+4*l*u-2*u^2=0 := by linear_combination h1-l*hc
  have h2s : 4*l^2-12*l*u-2*l*u^2+2*u^3=0 := by
    linear_combination h2-(l^2-4*l*u+3*u^2)*hc
  have hlin : (l+1)*u+2=0 := by
    linear_combination (-1/8:K)*(h2s+(u+l)*h1s-(8+4*u)*hc)
  have hu : 3*u-2*l+2=0 := by linear_combination u*hc-(l-1)*hlin
  have hL : 7*l-10=0 := by
    linear_combination (1/4:K)*(9*h1s-12*l*hu+2*(3*u+2*l-2)*hu-16*hc)
  have hbad : (198:K)=0 := by linear_combination 49*hc-(7*l+10)*hL
  norm_num at hbad

/-- The three gradient components, obtained by differentiating the explicit sample potential. -/
def du (u w l : K) := A l-(2*l^2+8)*w-2*u^2-4*u*w+4*l*u
def dw (u w l : K) := A l-(2*l^2+8)*u+2*w^2-2*u^2
def dl (u w l : K) := Ap l*(u+w)-2*l^3-4*l*u*w+2*u^2-12*l

/-- Actual sample affine constraint and multiplier rows; both affine axes excluded.
This still awaits the equality to the original AQuadric.Input.sample rows. -/
theorem no_sample_axes (u w l m : K) (h0 : 2*u*w-(l^2+2)=0)
    (hU : du u w l+2*m*w=0) (hW : dw u w l+2*m*u=0)
    (hL : dl u w l-2*m*l=0) : u ≠ 0 ∧ w ≠ 0 := by
  constructor
  · intro hz
    subst u
    have hc : l^2+2=0 := by linear_combination -h0
    have h1 : A l+2*w^2=0 := by simpa [dw] using hW
    have h2 : l*A l+B l*w+Ap l*w^2=0 := by
      unfold du dw dl A B Ap at *
      linear_combination l*hU+w*hL
    exact u_axis_impossible l w hc h1 h2
  · intro hz
    subst w
    have hc : l^2+2=0 := by linear_combination -h0
    have h1 : A l+4*l*u-2*u^2=0 := by
      unfold du at hU
      linear_combination hU
    have h2 : l*A l+B l*u+(Ap l-2*l)*u^2+2*u^3=0 := by
      unfold du dw dl A B Ap at *
      linear_combination l*hW+u*hL
    exact w_axis_impossible l u hc h1 h2

end MultiplicationBudget.AResultant.SampleAxes
