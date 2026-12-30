import ArcadeUnits
import Mathlib.Algebra.Group.Hom.Basic

namespace AbelSurface
variable {V : Type*} [AddCommGroup V]

-- Two independent tests, each onto, jointly onto with the other.
theorem cover (a b : V →+ ℤ) (joint : ∀ r s : ℤ, ∃ x, a x = r ∧ b x = s)
    (v : V) : ∃ x y, a x = 0 ∧ b y = 0 ∧ x+y = v := by
  obtain ⟨x,h,k⟩ := joint 0 (b v)
  exact ⟨x,v-x,h,by rw [map_sub,k,sub_self], by abel⟩

def whole (x : ℚ) := ∃ m : ℤ, x = m

theorem closed_add {a b : ℚ} (h : whole a) (k : whole b) : whole (a+b) := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := k
  exact ⟨m+n,(Int.cast_add m n).symm⟩

theorem closed_sub {a b : ℚ} (h : whole a) (k : whole b) : whole (a-b) := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨n,rfl⟩ := k
  exact ⟨m-n,(Int.cast_sub m n).symm⟩

theorem two_cuts (a b : V →+ ℤ) (joint : ∀ r s : ℤ, ∃ x, a x = r ∧ b x = s)
    (f : V →+ ℚ) (h : ∀ v, a v = 0 → whole (f v))
    (k : ∀ v, b v = 0 → whole (f v)) (v : V) : whole (f v) := by
  obtain ⟨x,y,hx,hy,e⟩ := cover a b joint v
  rw [←e,map_add]
  exact closed_add (h x hx) (k y hy)

theorem fixed_edge (c m : ℤ) (e : c+c = 4*m) : 2 ∣ c := by omega

theorem swap_even {I : Type*} (c : I → ℤ) (σ : I → I) (i : I) (fix : σ i = i)
    (pair : ∀ j, 4 ∣ c j + c (σ j)) : 2 ∣ c i := by
  obtain ⟨m,h⟩ := pair i
  rw [fix] at h
  exact fixed_edge _ _ h

end AbelSurface
