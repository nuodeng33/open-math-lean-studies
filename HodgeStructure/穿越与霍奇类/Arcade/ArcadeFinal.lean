import ArcadeCommon

namespace AbelSurface
variable {V B C H : Type*} [AddCommGroup V] [AddCommGroup B] [AddCommGroup C] [AddCommGroup H]

-- q is the discriminant map. eval tests the rational vector against the
-- unimodular ambient lattice. The last hypothesis tests the missing-slot
-- tensor modulo two after the paired coefficients disappear.
theorem last_class {I : Type*}
    (D E : Frame V) (joint : ∀ r s : ℤ, ∃ v, D.a v = r ∧ E.a v = s)
    (q : B →+ C) (u : C) (w : B) (hw : q w = u+u)
    (split : ∀ t : C, ∃ y : C, ∃ z : ℤ, t = y + z • u ∧ y+y = 0)
    (b : Fin 6 → B)
    (ev : B → V →+ ℚ)
    (unimod : ∀ x, (∀ y, whole (ev x y)) → q x = 0)
    (two : ∀ i, tested D (ev (b i-b 0)) ∧ tested E (ev (b i-b 0)))
    (c : I → ℤ) (swaps : ∀ i : I, ∃ σ : I → I, σ i = i ∧ ∀ j, 4 ∣ c j + c (σ j))
    (modtwo : (∀ i, 2 ∣ c i) → ∃ v : C, q (b 0) = v+v)
    (f : Fin 6 → B →+ H) (A : AddSubgroup H)
    (five : ∀ i v, q v = 0 → f i v ∈ A)
    (large : (∑ i, f i w) ∈ A) :
    (∑ i, f i (b i)) ∈ A := by
  refine six_reduction q u w hw split b ?_ ?_ f A five large
  · intro i
    exact unimod _ (equal_inputs D E joint _ (two i).1 (two i).2)
  · apply modtwo
    intro i
    obtain ⟨σ,h,hσ⟩ := swaps i
    exact swap_even c σ i h hσ

end AbelSurface
