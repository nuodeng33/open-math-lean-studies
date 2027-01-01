import RootLiftLow
import RootLiftHigh

namespace KSRootLift

variable {R U M V : Type} [CommRing R]
  [AddCommGroup U] [AddCommGroup M] [AddCommGroup V]
  [Module R U] [Module R M] [Module R V]

variable {s : R} {p : U →ₗ[R] M} {i : M →ₗ[R] V}

theorem flat (e : Step s p i) (low : ∀ u, i (p u) = 0 → p u = 0)
    (x y : M) (h : s • s • x = s • s • y) : s • x = s • y := by
  have z := one_step e low (x-y) (by rw [smul_sub,smul_sub,h,sub_self])
  exact sub_eq_zero.mp ((smul_sub s x y).symm.trans z)

theorem cosets (e : Step s p i) (x y : M) :
    (∃ z, s • z = x-y) → i x = i y := by
  intro h
  have u := (e.right _).mpr h
  rwa [map_sub,sub_eq_zero] at u

theorem identify (e : Step s p i) (x y : M) :
    (∃ u, i (p u) = i x-i y) ↔ ∃ z : M, s • (s • z) = s • x - s • y := by
  constructor
  · rintro ⟨u,h⟩
    have h' : i ((x-y)-p u) = 0 := by rw [map_sub,map_sub,h,sub_self]
    obtain ⟨z,hz⟩ := (e.right _).mp h'
    exact ⟨z,by rw [hz,smul_sub,smul_sub,left_zero e,sub_zero]⟩
  · rintro ⟨z,hz⟩
    have h' : s • ((x-y) - s • z) = 0 := by rw [smul_sub,smul_sub,hz,sub_self]
    obtain ⟨u,hu⟩ := (e.left _).mp h'
    exact ⟨u,by rw [hu,map_sub,map_sub,right_zero e,sub_zero]⟩

variable {N W : Type} [AddCommGroup N] [AddCommGroup W]
    [Module R N] [Module R W] {q : V →ₗ[R] N} {j : N →ₗ[R] W}

theorem centre (e : Step s q j)
    (m : ∀ x, q x = 0 ↔ ∃ y, i y = x)
    (high : ∀ x, ∃ u, j (q u) = j x)
    (tors : ∃ n : ℕ, ∀ x : N, s^n • x = 0)
    (v : V) : j (q v) = 0 ↔ ∃ y, i y = v := by
  rw [← m]
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := (e.right _).mp hz
    exact hy.symm.trans (high_zero e high tors y)
  · intro h
    rw [h,map_zero]

end KSRootLift