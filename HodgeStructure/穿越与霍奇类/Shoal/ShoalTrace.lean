import ShoalResidue

namespace LocalArity
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {ι : Type} [Fintype ι]
  {K : Submodule R (ι → R)} {b : R}

def budget (K : Submodule R (ι → R)) : Ideal R where
  carrier := {b | row ι b ∈ proper K}
  zero_mem' := (proper K).zero_mem
  add_mem' := fun h h' => (proper K).add_mem h h'
  smul_mem' := fun s _ h => (proper K).smul_mem s h

theorem free_row (hb : b ∈ coefficients K) : row ι b ∈ proper K := by
  have h : coefficients K ≤ budget K := by
    apply Ideal.span_le.mpr
    rintro _ ⟨v,hv,i,rfl⟩
    exact generator hv i
  exact h hb

theorem exact_test {v : Option ι → R} (hv : v ∈ shifted K) :
    v ∈ proper K ↔ v none ∈ coefficients K := by
  constructor
  · intro h
    exact short_test (min_ideal.mp (le_refl (coefficients K))) le_rfl h
  · intro h
    have ha := omit_row ((shifted K).sub_mem hv (constant_row K (v none)))
      none (sub_self (v none))
    exact sub_add_cancel v (row ι (v none)) ▸ (proper K).add_mem ha (free_row h)

theorem exact_budget (K : Submodule R (ι → R)) : budget K = coefficients K := by
  ext b
  exact exact_test (constant_row K b)

theorem same_coset {v w : Option ι → R} (hv : v ∈ shifted K) (hw : w ∈ shifted K) :
    v - w ∈ proper K ↔ v none - w none ∈ coefficients K :=
  exact_test ((shifted K).sub_mem hv hw)

omit [Fintype ι] in
theorem all_values (K : Submodule R (ι → R)) (b : R) :
    ∃ v ∈ shifted K, v none = b := ⟨row ι b,constant_row K b,rfl⟩

end
end LocalArity
