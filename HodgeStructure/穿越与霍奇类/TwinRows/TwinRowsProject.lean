import TwinRowsDouble

namespace TwinRows

open Function Finset
open scoped Classical

variable {I V : Type*}

theorem edges_apart (f : I × Bool → V × Bool) (hf : Injective f)
    (a : I → Bool) (i j : I) :
    f (i,flip a true i) ≠ f (j,flip a false j) := by
  intro h
  obtain ⟨h1,h2⟩ := Prod.mk.inj (hf h)
  subst j
  simp [flip] at h2

theorem other (f : I × Bool → V × Bool) (hf : Injective f)
    (a : I → Bool) (hs : Surjective (useSlot f a false)) :
    Injective (useSlot f a true) := by
  intro i j hij
  obtain ⟨k,hk⟩ := hs (useSlot f a true i)
  have diff (l : I) (hl : useSlot f a true l = useSlot f a false k) :
      (f (l,flip a true l)).2 ≠ (f (k,flip a false k)).2 :=
    fun h => edges_apart f hf a l k (Prod.ext hl h)
  have eq := two_bool (diff i hk.symm) (diff j (hij.symm.trans hk.symm))
  exact congrArg Prod.fst (hf (Prod.ext hij eq))

theorem split_all [Finite I] (f : I × Bool → I × Bool) (hf : Injective f) :
    ∃ a, ∀ b, Injective (useSlot f a b) := by
  obtain ⟨a,ha⟩ := first f hf
  refine ⟨a,?_⟩
  rintro (_|_)
  · exact ha
  · exact other f hf a (Finite.surjective_of_injective ha)

end TwinRows
