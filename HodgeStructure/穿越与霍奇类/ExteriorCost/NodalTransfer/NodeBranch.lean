import Mathlib.Tactic.NoncommRing
namespace NodalTransfer

variable {R : Type*} [Ring R]

def xval (a : R) := a*(1-a)
def yval (a : R) := a*xval a
def revY (b : R) := (1-b)*xval b

theorem branch (a : R) :
   (xval a)*(yval a)=(yval a)*(xval a) ∧
   (yval a)^2=(xval a)*(yval a)-(xval a)^3 := by
  unfold yval xval
  constructor <;> noncomm_ring

theorem branch_rev (b : R) :
   (xval b)*(revY b)=(revY b)*(xval b) ∧
   (revY b)^2=(xval b)*(revY b)-(xval b)^3 := by
  unfold revY xval
  constructor <;> noncomm_ring

theorem xy_cross (a b : R) (h : a*b=0) :
    xval a*xval b=0 ∧ xval a*revY b=0 ∧
    yval a*xval b=0 ∧ yval a*revY b=0 := by
  unfold yval revY xval
  have h2 (u : R) : a * (b * u)=0 := by rw [←mul_assoc,h,zero_mul]
  refine ⟨?_,?_,?_,?_⟩ <;> noncomm_ring [h,h2]

theorem yx_cross (a b : R) (h : b*a=0) :
    xval b*xval a=0 ∧ revY b*xval a=0 ∧
    xval b*yval a=0 ∧ revY b*yval a=0 := by
  unfold yval revY xval
  have h2 (u : R) : b * (a * u)=0 := by rw [←mul_assoc,h,zero_mul]
  refine ⟨?_,?_,?_,?_⟩ <;> noncomm_ring [h,h2]

end NodalTransfer
