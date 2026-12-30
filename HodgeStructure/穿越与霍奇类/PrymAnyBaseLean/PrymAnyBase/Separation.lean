import PrymAnyBase.Reflection

namespace PrymAnyBase

theorem paired_label {G X I : Type} [Lean.Grind.AddCommGroup G]
    (same : (I → G) → X → (I → G) → X → Prop)
    (odd : ∀ a : G, a+a=0 → a=0)
    (size : ∀ i : I, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (spectra : ∀ z x w y, same z x w y → ∀ i j, i ≠ j →
      (z i-w i)+(z j-w j)=0)
    (origin : (I → G) → X) (rank : (I → G) → X → Nat)
    (unique : ∀ z x, rank z x = 0 ↔ x = origin z)
    (move : ∀ z x, ∃ f : X → X, Function.Injective f ∧ f x = origin z ∧
      ∀ v w, same z v z w → same z (f v) z (f w))
    (identified : ∀ z v w, same z v z w → rank z v = rank z w)
    (z w : I → G) (x y : X) (h : same z x w y) : z=w ∧ x=y := by
  have he := cyclic_recovery z w odd size (spectra z x w y h)
  subst w
  obtain ⟨f,inj,ht,hf⟩ := move z x
  have hx := (unique z (f x)).mpr ht
  have hy : rank z (f y)=0 := (identified z _ _ (hf x y h)).symm.trans hx
  exact ⟨rfl,inj (ht.trans ((unique z (f y)).mp hy).symm)⟩

end PrymAnyBase
