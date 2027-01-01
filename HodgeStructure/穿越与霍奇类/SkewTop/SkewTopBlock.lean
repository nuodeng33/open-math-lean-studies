import SkewTopFiber

namespace SkewTop

open Equiv Equiv.Perm
variable {n : ℕ}

theorem all_recipes {σ : Perm (Sites n)} (h : together σ) :
    ∃ r, wire r = σ := by
  let p := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp (fiber_surj h))
  refine ⟨(p, fun i => (σ (i,false)).2), ?_⟩
  apply Equiv.ext
  rintro ⟨i,b⟩
  exact (fiber h i b).symm

theorem has_wire (r : Recipe n) : together (wire r) := fun _ => rfl

theorem even_base (p : Perm (Fin n)) :
    sign (prodCongrLeft (fun _ : Bool => p)) = 1 := by
  rw [sign_prodCongrLeft, Finset.prod_const, Finset.card_univ, Fintype.card_bool]
  exact Int.units_sq _

theorem sign_single (b : Bool) :
    ((↑(sign (switch b)) : ℤ) : ℚ) = entry (switch b false) (switch b true) := by
  cases b
  · simp [switch, entry]
  · rw [off,on]
    simp [switch,sign_swap (by decide : false ≠ true), entry]

end SkewTop
