import TwiceRootExact
import TwiceRootPair

namespace TwiceRoot

variable {K F V X : Type*} [Field K] [AddCommGroup F] [Module K F]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    [FiniteDimensional K F] [FiniteDimensional K V]
    {s : (F × F) →ₗ[K] V} {p : V →ₗ[K] X} {i : F →ₗ[K] X} {q : ℕ}

theorem exact_read (b : Branches s p i q) (h : (2 : K) ≠ 0)
    (upper : Module.finrank K V ≤ 2 * Module.finrank K F) :
    Module.finrank K V = 2 * Module.finrank K F ∧
      Function.Bijective s ∧ p.range = i.range ∧
        ∀ v, p v = 0 ↔ ∃! y, s (0,y) = v := by
  have r := asReads b h
  have full := fill r upper
  exact ⟨le_antisymm upper (twice r),full,
    (image r full.2).trans (two_range i h),invisible r full.2⟩

end TwiceRoot
