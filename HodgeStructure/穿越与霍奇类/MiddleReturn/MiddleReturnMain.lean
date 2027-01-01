import MiddleReturnFull

namespace MiddleReturn

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]

open Filter

variable [CharZero K] [FiniteDimensional K V]
  {I : Type*} {U : I → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]

theorem one_return {A : Module.End K V}
    (rows : ∀ i, V →ₗ[K] U i) (B : ∀ i, Module.End K (U i))
    (weight : I → K)
    (hall : ∀ i, Model (B i)) (hw : ∀ i, weight i ≠ 0)
    (sees : ∀ x, (∀ i, rows i x = 0) → x = 0)
    (reads : ∀ i x, rows i (A x) = weight i • B i (rows i x))
    {c : ℕ} (hc : c ≠ 0) (D : Module.End K V) :
    ∀ᶠ t : ℕ in atTop, ∀ {R W : Type*} [Ring R] [Algebra K R]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (φ : R →ₐ[K] Module.End K W) {s q r x y e p a b : R},
      s * s = s → q * q = q → r * r = r → r * q = 0 →
      s * q = q * s → s * r = r * s → p = s * cut q r →
      e * e = e → cornerNil φ.toRingHom e →
      x * e = x → e * y = y → p * x = x → (1 + x * y) * p = b * a →
      ∀ (d : K) (f : W →ₗ[K] V), (∀ v, φ p v = v → f v = 0 → v = 0) →
      (∀ v, (A + (t : K)^c • D) (f (φ p v)) = d • f (φ p v + φ (x * y) v)) →
      ∃ u : R, u * (a * p) = p := by
  refine (test_large rows B weight hall hw sees reads hc D).mono ?_
  intro t h R W _ _ _ _ _ φ s q r x y e p a b hs hq hr h0 h1 h2 hp he hn hx hy hm hxy
  have hid : p * p = p := by rw [hp]; exact summand hs hq hr h0 h1 h2
  exact vary_target φ h hid he hn hx hy hm hxy

end MiddleReturn
