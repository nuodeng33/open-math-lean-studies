import CoframeDrop

noncomputable section
namespace Coframe

variable {R E F : Type*} [CommRing R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] {b : ℕ}

def fixedCol (R F : Type*) [CommRing R] [AddCommGroup F] (i : Fin b) :
    F × (Fin b → R) := (0, Pi.single i 1)

theorem cancel (S : (E × (Fin b → R)) ≃ₗ[R] (F × (Fin b → R)))
    (z : Fin b → F × (Fin b → R))
    (m : Mixed R (fun i => S (fixedCol R E i)) z)
    (n : Mixed R (fixedCol R F) z)
    (c : Cost R (F × (Fin b → R))) (k : ℕ)
    (first : ∀ j, c.fee (move m j) ≤ k) (second : ∀ j, c.fee (move n j) ≤ k) :
    ∃ (U : (F × (Fin b → R)) ≃ₗ[R] (F × (Fin b → R))) (T : E ≃ₗ[R] F),
      c.fee U ≤ 2 * b * k ∧
      (∀ y : Fin b → R, U (S (0,y)) = (0,y)) ∧
      (∀ x, T x = (U (S (x,0))).1) ∧ (∀ y, T.symm y = (S.symm (U.symm (y,0))).1) := by
  obtain ⟨U,h,g⟩ := align m n c k first second
  have a := rows (S.trans U) g
  obtain ⟨T,j,l⟩ := compress (S.trans U) a
  exact ⟨U,T,h,a,j,l⟩

end Coframe
