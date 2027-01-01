import KESplit

namespace KapEval

variable {R M U L : Type} [CommRing R] [AddCommGroup L]
  [AddCommGroup M] [Module R M] [AddCommGroup U] [Module R U]

theorem main (i : U →ₗ[R] M) (q : M →ₗ[R] U)
    (zi : ∀ z, q (i z) = 0) (ii : Function.Injective i)
    (iq : Function.Surjective q) (exact0 : ∀ x, q x = 0 → ∃ z, i z = x)
    (N h : M →ₗ[R] M) (comm : respects (d i q) (d i q) N)
    (eq : ∀ x, q (N x) = q (h (i (q x))))
    (σ : (M →ₗ[R] M) → L) (τ : ((M × M) →ₗ[R] (M × M)) → L)
    (add : ∀ a b, respects (d i q) (d i q) a → respects (d i q) (d i q) b →
       σ (a - b) = σ a - σ b)
    (cyclic : ∀ (u : M →ₗ[R] M × M) (v : M × M →ₗ[R] M),
      respects (d i q) standard u → respects standard (d i q) v →
        σ (v.comp u) = τ (u.comp v)) :
    ∃! A : U →ₗ[R] U, (∀ x, N x = h (d i q x) + d i q (h x) + i (A (q x))) ∧
             σ N = τ (lift (d i q) h) + σ (endTerm i q A) := by
  have hs := square i q zi
  let B := (leave (d i q) h).comp (enter (d i q))
  have hb : respects (d i q) (d i q) B := product _ _ hs
  obtain ⟨A, hA, huniq⟩ := through i q ii iq exact0 (N-B)
      (commuting_sub _ _ _ comm hb) (remnant i q zi N h eq)
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · intro x
    have he : N x - B x = i (A (q x)) := hA x
    change N x = B x + i (A (q x))
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp he
  · have he : N - B = endTerm i q A := LinearMap.ext hA
    have ht : σ B = τ (lift (d i q) h) := by
      rw [← flip _ h hs]
      exact cyclic _ _ (into _ hs) (out _ _ hs)
    rw [← ht, ← he, add N B comm hb, add_comm, sub_add_cancel]
  · intro C hC
    apply huniq
    intro x
    change N x - B x = i (C (q x))
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact hC.1 x

end KapEval
