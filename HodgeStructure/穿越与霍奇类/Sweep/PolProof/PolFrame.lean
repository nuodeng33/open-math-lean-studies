import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.Int.Basic

/-! Integral changes of polarized coordinates, including non-unimodular types. -/
namespace PolFrame
open scoped Classical
variable {I V : Type*} [AddCommGroup V]

structure Frame (d : I → ℕ) (β : V →+ V →+ ℤ) where
  e : I → V
  f : I → V
  ee : ∀ i k, β (e i) (e k) = 0
  ff : ∀ i k, β (f i) (f k) = 0
  ef : ∀ i k, β (e i) (f k) = if i=k then (d i : ℤ) else 0

namespace Frame
variable {d : I → ℕ} {β : V →+ V →+ ℤ}
  (F : Frame d β) {i k : I} {b : ℕ}

noncomputable def left (i k : I) (b : ℕ) (j : I) : V :=
  if j=k then F.e k + b • F.e i else F.e j

noncomputable def right (i k : I) (j : I) : V :=
  if j=i then F.f i - F.f k else F.f j

theorem leftLeft (i k : I) (b : ℕ) (a c : I) :
    β (F.left i k b a) (F.left i k b c) = 0 := by
  unfold left
  split <;> split <;> simp [map_add,map_nsmul,F.ee]

theorem rightRight (i k : I) (a c : I) :
    β (F.right i k a) (F.right i k c) = 0 := by
  unfold right
  split <;> split <;> simp [map_sub,F.ff]

theorem leftRight (hne : i ≠ k) (hd : d k = b*d i) (a c : I) :
    β (F.left i k b a) (F.right i k c) = if a=c then (d a : ℤ) else 0 := by
  by_cases ha : a=k
  · subst a
    by_cases hc : c=i
    · subst c
      simp [left,right,map_add,map_sub,map_nsmul,F.ef,hne,Ne.symm hne,hd]
    · simp [left,right,hc,Ne.symm hc,F.ef]
  · by_cases hc : c=i
    · subst c
      simp [left,right,ha,F.ef]
    · simp [left,right,ha,hc,F.ef]

noncomputable def shear (hne : i ≠ k) (hd : d k = b*d i) : Frame d β where
  e := F.left i k b
  f := F.right i k
  ee := F.leftLeft i k b
  ff := F.rightRight i k
  ef := F.leftRight hne hd

noncomputable def dir (j : I) (s : Bool) : V := if s then F.e j else F.f j

theorem fixed (hne : i ≠ k) (hd : d k = b*d i) {j : I} (hi : i ≠ j) (hk : k ≠ j)
    (s : Bool) : (F.shear hne hd).dir j s = F.dir j s := by
  simp [dir,shear,left,right,Ne.symm hi,Ne.symm hk]

end Frame
end PolFrame
