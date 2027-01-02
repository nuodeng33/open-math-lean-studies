import RgSpread

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

variable (J : Submodule K (Module.End K V))

theorem expand (symB : ∀ u z, B u z = B z u) (u v w z : V) :
    mat B z w * (mat B v u - mat B u v) +
      (mat B v u - mat B u v) * mat B w z =
      B w v • (mat B z u - mat B u z) +
      B w u • (mat B v z - mat B z v) := by
  rw [mul_sub,sub_mul,mat_mul,mat_mul,mat_mul,mat_mul,symB v w,symB u w,
    smul_sub,smul_sub]
  abel

theorem all_skew (symB : ∀ u z, B u z = B z u)
    (inj : Function.Injective B)
    (gen : ∀ u v, act J (mat B u v) (mat B v u))
    (X : Module.End K V) (sk : Preserves B X) (inside : X ∈ J) (ne : X ≠ 0)
    (u z : V) : mat B z u - mat B u z ∈ J := by
  obtain ⟨v,hv⟩ : ∃ v, X v ≠ 0 := by
    by_contra! h
    exact ne (LinearMap.ext h)
  obtain ⟨w,hw⟩ : ∃ w, B w (X v) ≠ 0 := by
    by_contra! h
    apply hv
    apply inj
    apply LinearMap.ext; intro w
    rw [symB, h, map_zero,LinearMap.zero_apply]
  have row (t : V) : mat B (X v) t - mat B t (X v) ∈ J := by
    rw [← give_row B X sk]
    exact gen _ _ _ inside
  have h := gen z w _ (row u)
  rw [expand B symB] at h
  apply (J.smul_mem_iff hw).mp
  simpa using J.sub_mem h (J.smul_mem (B w u) (row z))

end RootGroups
