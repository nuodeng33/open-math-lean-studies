import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Units.Basic

namespace Pivot
variable {R : Type*} [CommRing R]

@[ext] structure Pt (R : Type*) where
  x : R
  y : R
  z : R

def diff (u v : Pt R) : Pt R := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

def lin (a b c : R) (u v w : Pt R) : Pt R :=
  ⟨a*u.x + b*v.x + c*w.x, a*u.y + b*v.y + c*w.y, a*u.z + b*v.z + c*w.z⟩

def det (u v w : Pt R) : R :=
  u.x*(v.y*w.z-v.z*w.y)-u.y*(v.x*w.z-v.z*w.x)+u.z*(v.x*w.y-v.y*w.x)

def full (u v w : Pt R) : Prop :=
  ∀ t : Pt R, ∃ a b c : R, lin a b c u v w = t

theorem det_right (u v w t : Pt R) :
    lin (det t v w) (det u t w) (det u v t) u v w =
      ⟨det u v w*t.x,det u v w*t.y,det u v w*t.z⟩ := by
  ext <;> simp only [lin,det] <;> ring

theorem full_of_unit {u v w : Pt R} (h : IsUnit (det u v w)) : full u v w := by
  obtain ⟨k,hk⟩ := isUnit_iff_exists_inv.mp h
  intro t
  refine ⟨k * det t v w,k * det u t w,k * det u v t,?_⟩
  have h1 := det_right u v w t
  ext
  · have hx := congrArg Pt.x h1
    simp only [lin] at hx ⊢
    linear_combination k * hx + t.x * hk
  · have hy := congrArg Pt.y h1
    simp only [lin] at hy ⊢
    linear_combination k * hy + t.y * hk
  · have hz := congrArg Pt.z h1
    simp only [lin] at hz ⊢
    linear_combination k * hz + t.z * hk

end Pivot
