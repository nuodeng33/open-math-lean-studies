import KSFullDeckSections

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed

abbrev Γ := Period × Period

def holonomy : Period →+ Pair where
  toFun := displacement
  map_zero' := by simp [displacement]
  map_add' := displace

def offset (a : Γ) : V := ![0,0,0,0,(displacement a.1).1,(displacement a.1).2,
    (displacement a.2).1,(displacement a.2).2]

theorem offsetAdd (a b : Γ) : offset (a+b) = offset a + offset b := by
  funext i
  fin_cases i <;> simp [offset,displace]

theorem offsetZero : offset 0 = 0 :=
  left_eq_add.mp ((congrArg offset (add_zero (0:Γ))).symm.trans (offsetAdd 0 0))

theorem fourZero (a : Γ) : plane (offset a) := ⟨rfl,rfl,rfl,rfl⟩

def shift (a : Γ) (z : V) := z + offset a

theorem shiftZero (z : V) : shift 0 z = z := by rw [shift,offsetZero,add_zero]

theorem shiftPlus (a b : Γ) (z : V) : shift (a+b) z = shift b (shift a z) := by
  rw [shift,offsetAdd,←add_assoc]; rfl

theorem shiftPlane (a : Γ) (x : V) (h : plane x) : plane (shift a x) := by
  obtain ⟨a,b,c,d⟩ := h
  simp [shift,plane,offset,a,b,c,d]

theorem shiftAnalytic (a : Γ) : ContDiff ℂ ω (shift a) :=
   contDiff_id.add contDiff_const

theorem axes (i : I) (h : i.val < 4) (a : Γ) (x : V) :
    shift a x i = x i := by
  have t : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    revert h
    fin_cases i <;> decide
  rcases t with rfl|rfl|rfl|rfl <;> simp [shift,offset]

end
end KSDeck