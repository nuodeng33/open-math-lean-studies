import ExtractTransfer

open Module
open scoped Classical
noncomputable section
namespace Extract

variable {K T V : Type*} [Field K] [AddCommGroup T] [Module K T]
  [AddCommGroup V] [Module K V]

variable {E : Type*} [AddCommGroup E] [Module K E]


theorem lift [FiniteDimensional K V] {a : T →ₗ[K] E} {x : E} {y : V} {d : ℕ}
    (f : E →ₗ[K] V) (im : f x = y)
    (c : Fin d → Dual K E → K) (z : Dual K V → Fin d → T)
    (eq : ∀ l : Dual K E, (l x)^d + ∑ i, c i l * (l x)^(d-1-i.val) = 0)
    (law : ∀ (w : Dual K V) i, w (f (a (z w i))) = c i (w.comp f)) :
    ∃ l : List T, Path (f.comp a) y z ⊥ l ∧ l.length ≤ finrank K V ∧
      ∃ b ∈ Submodule.span K {t | t ∈ l}, f (a b) = y :=
  finite_return (transport f im c z eq law)

theorem invisible {a : T →ₗ[K] E} {x : E} {y : V} {d : ℕ}
    (f : E →ₗ[K] V) (im : f x = y) (no : ∀ b, f (a b) ≠ y)
    (c : Fin d → Dual K E → K) (z : Dual K V → Fin d → T)
    (law : ∀ (w : Dual K V) i, w (f (a (z w i))) = c i (w.comp f)) :
    ¬ ∀ l : Dual K E, (l x)^d + ∑ i, c i l * (l x)^(d-1-i.val) = 0 := by
  intro h
  obtain ⟨b,hb⟩ := inside (transport f im c z h law)
  exact no b hb

end Extract
end
