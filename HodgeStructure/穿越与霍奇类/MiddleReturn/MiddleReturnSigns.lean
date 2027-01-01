import MiddleReturnHyperplane

namespace MiddleReturn

variable {K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

theorem sign_ker (l : V →ₗ[K] K) (b : V →ₗ[K] V →ₗ[K] K)
    (h x : V) (hp : 0 < b h h) (hn : ∀ v, l v = 0 → v ≠ 0 → b v v < 0)
    (hx : ∀ w, b x w = 0) (hx' : ∀ w, b w x = 0) : x = 0 := by
  by_contra hh
  have hnz : l x ≠ 0 := by
    intro hz
    exact (hn x hz hh).ne (hx x)
  let t := l h / l x
  have h0 : l (h - t • x) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ (l h) hnz, sub_self]
  have he : b (h - t • x) (h - t • x) = b h h := by
    rw [map_sub, map_smul, hx', smul_zero, sub_zero, map_sub b, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, hx,smul_zero,sub_zero]
  have hg := he.symm ▸ hp
  by_cases hhx : h - t • x = 0
  · rw [hhx, map_zero] at hg
    exact (lt_irrefl _) hg
  · exact (hn _ h0 hhx).not_ge hg.le

end MiddleReturn
