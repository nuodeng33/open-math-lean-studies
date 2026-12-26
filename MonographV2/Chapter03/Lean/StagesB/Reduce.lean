module

public import StagesB.Inverse
public import Mathlib.Tactic.FieldSimp

/-! Remove the two translation coordinates, retaining an explicit inverse
for every 31-slot solution. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open AffineB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 48000

abbrev Reduced (R : Type) := Fin 29 → R

variable {R : Type} [CommRing R]

def shorten (x : Labels R) : Reduced R :=
  ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,x 14,x 15,x 16,x 17,x 18,x 19,x 20,x 22,x 23,x 24,x 25,x 26,x 27,x 28,x 29,x 30]

def extend (v : Reduced R) : Labels R :=
  ![v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,-2*v 14,v 13,v 14,v 15,v 16,v 17,v 18,v 19,-2*v 21,v 20,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 28]

lemma left (v : Reduced R) : shorten (extend v) = v := by
  funext j
  fin_cases j <;> rfl

lemma right {x : Labels R} (h₁ : H x 29 = 0) (h₂ : H x 30 = 0) :
    extend (shorten x) = x := by
  rw [(direction_rows x).1] at h₁
  rw [(direction_rows x).2] at h₂
  have he : -2*x 15 = x 13 := by rw [neg_mul,eq_comm];exact eq_neg_of_add_eq_zero_left h₁
  have hf : -2*x 23 = x 21 := by rw [neg_mul,eq_comm];exact eq_neg_of_add_eq_zero_left h₂
  funext j
  fin_cases j <;> first | rfl | exact he | exact hf

lemma normalized (v : Reduced R) : H (extend v) 29 = 0 ∧ H (extend v) 30 = 0 := by
  rw [(direction_rows _).1,(direction_rows _).2]
  change -2*v 14+2*v 14 = 0 ∧ -2*v 21+2*v 21 = 0
  simp only [neg_mul,neg_add_cancel,and_self]

def basePart (y : Labels R) : Reduced R := fun i => y (i.castLE (by decide))
def reducedH (x : Reduced R) : Reduced R := basePart (H (extend x))
def reducedFiber (v : Reduced R) := {x : Reduced R // reducedH x = v}

omit [CommRing R] in
lemma merge {x y : Labels R} (he : basePart x = basePart y)
    (ha : x 29 = y 29) (hb : x 30 = y 30) : x = y := by
  funext j
  by_cases hj : j.val < 29
  · exact congrFun he ⟨j.val,hj⟩
  by_cases h : j = 29
  · exact h.symm ▸ ha
  rw [show j = 30 by omega,hb]

def slice {y : Labels R} (ha : y 29 = 0) (hb : y 30 = 0) :
    Points H y ≃ reducedFiber (basePart y) where
  toFun x := ⟨shorten x.val,by
    rw [reducedH,right (by rw [x.property,ha]) (by rw [x.property,hb]),x.property]⟩
  invFun x := ⟨extend x.val,merge x.property
    ((normalized x.val).1.trans ha.symm) ((normalized x.val).2.trans hb.symm)⟩
  left_inv x := by
    apply Subtype.ext
    exact right (x := x.val) (by rw [x.property,ha]) (by rw [x.property,hb])
  right_inv x := by apply Subtype.ext;exact left x.val

variable {K : Type} [Field K] [CharZero K] (y : Labels K)

def center := moveY y (-(y 29)/8) (-(y 30)/8)

lemma center_rows : center y 29 = 0 ∧ center y 30 = 0 := by
  rw [center,(translation_head ..).1,(translation_head ..).2]
  constructor <;> ring

def reduceFiber : Points H y ≃ reducedFiber (basePart (center y)) :=
  (transfer y (-(y 29)/8) (-(y 30)/8)).trans (slice (center_rows y).1 (center_rows y).2)

end
end MultiplicationBudget.StagesB
