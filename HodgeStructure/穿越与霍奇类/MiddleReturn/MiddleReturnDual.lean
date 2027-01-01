import MiddleReturnDirect

namespace MiddleReturn

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable {W : Type*} [AddCommGroup W] [Module K W]

theorem dual_ker [FiniteDimensional K W] (A : Module.End K W)
    (B : Module.End K V) (g : V →ₗ[K] W →ₗ[K] K)
    (hs : ∀ x y, g (B x) y = g x (A y))
    (hf : ∀ x : V, (∀ y, g x y = 0) → x = 0)
    (ha : ∀ y, A y = 0 → y = 0) (x : V) (h : B x = 0) : x = 0 := by
  have hi : Function.Injective A := by
    intro u v h'
    exact sub_eq_zero.mp (ha (u - v) (by rw [map_sub,h',sub_self]))
  apply hf
  intro w
  obtain ⟨y,rfl⟩ := LinearMap.surjective_of_injective hi w
  rw [← hs,h,map_zero,LinearMap.zero_apply]

end MiddleReturn
