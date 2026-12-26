import BRawShift
import BRawSmall

/-! The normalized quadratic difference is preserved exactly under translation. -/
namespace MultiplicationBudget.BRawRing
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [CommRing K] [Nontrivial K]

omit [Nontrivial K] in
lemma first_move (h : K) : Carries h first first := by
  intro x
  refine ⟨x,?_⟩
  simp only [first,LinearMap.coe_mk,AddHom.coe_mk,shift_scale]
  simp [shift]

omit [Nontrivial K] in
lemma second_move (h : K) : Carries h second second := by
  apply (first_move h).next
  refine ⟨2*h,?_⟩
  simp [first,shift,smul_eq_C_mul,map_ofNat]
  ring

omit [Nontrivial K] in
lemma quartic_move (g h : K) : Step h second (quartic g) (quartic (g+4*h)) := by
  refine ⟨(4*h^3+3*g*h^2,6*h^2+3*g*h),?_⟩
  simp [second,join_apply,first,shift,quartic,smul_eq_C_mul,taylor_mul,map_ofNat]
  ring

omit [Nontrivial K] in
lemma third_move (g h : K) : Carries h (third g) (third (g+4*h)) :=
  (second_move h).next (quartic_move g h)

structure Oct (K : Type) where
  g : K
  d : K
  a : K
  b : K

namespace Oct

def L (o : Oct K) := quartic o.g + second (o.a,o.d+1)
def R (o : Oct K) := quartic o.g + second (o.b,o.d)
def V (o : Oct K) := o.L*o.R
def frame (o : Oct K) := join (third o.g) o.V

lemma lPivot (o : Oct K) : Pivot o.L 4 :=
  (pivot_quartic _).adjust basis_two (by decide) _
lemma rPivot (o : Oct K) : Pivot o.R 4 :=
  (pivot_quartic _).adjust basis_two (by decide) _
lemma pivot (o : Oct K) : Pivot o.V 8 := o.lPivot.mul o.rPivot
lemma basis (o : Oct K) : Basis o.frame 8 := (basis_three _).next o.pivot (by decide)

structure Move (h : K) (o o' : Oct K) : Prop where
  base : o'.g = o.g+4*h
  left : shift h o.L = o'.L
  right : shift h o.R = o'.R

def slide (h : K) (o : Oct K) : Oct K where
  g := o.g + 4*h
  d := o.d + 6*h^2 + 3*o.g*h
  a := o.a + 2*h*(o.d+1) + 4*h^3 + 3*o.g*h^2
  b := o.b + 2*h*o.d + 4*h^3 + 3*o.g*h^2

omit [Nontrivial K] in
theorem moves (h : K) (o : Oct K) : Move h o (slide h o) := by
  refine ⟨rfl,?_,?_⟩
  · simp [slide,L,second,join_apply,first,shift,quartic,smul_eq_C_mul,taylor_mul,map_ofNat]
    ring
  simp [slide,R,second,join_apply,first,shift,quartic,smul_eq_C_mul,taylor_mul,map_ofNat]
  ring

end Oct

end
end MultiplicationBudget.BRawRing
