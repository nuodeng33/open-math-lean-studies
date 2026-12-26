module

public import MatrixCertificates.MultiplicationUpper
public import MatrixCertificates.Degree30Result
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-! The six-product maximum in the real, same-degree Euclidean model. -/
namespace MultiplicationBudget
open Polynomial

/-- Every degree-r coefficient vector with nonzero leading coefficient belongs
to the closure of the exactly degree-r six-product outputs. -/
def SixDenseAt (r : ℕ) : Prop := ∀ v : Fin (r+1) → ℝ, v (Fin.last r) ≠ 0 →
  v ∈ closure (Upper.coefficientOutputs r)

noncomputable def dSix : ℕ := sSup {r | SixDenseAt r}

theorem six_dense_at_thirty : SixDenseAt 30 := by
  intro v nonzero
  apply subset_closure
  let p := Degree30.readPoly (List.ofFn v)
  have entries (j : Fin 31) : p.coeff j = v j := by
    change (Degree30.readPoly (List.ofFn v)).coeff j = _
    rw [Degree30.read_coeff,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt)]
    simp only [Option.getD_some,List.getElem_ofFn]
  have eq : p.natDegree = 30 := by
    apply Nat.le_antisymm
    · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      change (Degree30.readPoly (List.ofFn v)).coeff i = 0
      have hl : (List.ofFn v).length ≤ i := by rw [List.length_ofFn]; omega
      rw [Degree30.read_coeff,List.getElem?_eq_none hl]
      rfl
    · apply Polynomial.le_natDegree_of_ne_zero
      exact (entries (Fin.last 30)).symm ▸ nonzero
  exact ⟨p,6,le_rfl,six_products_cover_degree_thirty p eq,eq,fun i=>(entries i).symm⟩

theorem not_six_dense_at_thirty_one : ¬ SixDenseAt 31 := by
  intro den
  have empty : Upper.coefficientOutputs 31 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro v ⟨p,n,hn,prog,deg,_⟩
    exact no_degree_31_at_most_six hn (fun a ha=>by
      have h := Normal.compatible_start.span_degree_le (Normal.inputs_le ha)
      simpa using h) prog deg
  have := den (fun _=>1) (by norm_num)
  simp [empty] at this

theorem six_dense_degree_le {r : ℕ} (h : SixDenseAt r) : r ≤ 32 := by
  by_contra! high
  obtain ⟨v,lead,out⟩ := Upper.fails_same_degree_density r high
  exact out (h v lead)

/-- Degree 32 is the sole unresolved possibility above the proved coverage
at 30. This disjunction does not assert either candidate is the maximum. -/
theorem dSix_eq_thirty_or_thirty_two : dSix = 30 ∨ dSix = 32 := by
  let S : Set ℕ := {d | SixDenseAt d}
  have ne : S.Nonempty := ⟨30,six_dense_at_thirty⟩
  have b : BddAbove S := ⟨32,fun _ h=>six_dense_degree_le h⟩
  have member : SixDenseAt dSix := Nat.sSup_mem ne b
  have lb : 30 ≤ dSix := le_csSup b (show 30 ∈ S from six_dense_at_thirty)
  have ub := six_dense_degree_le member
  have gap : dSix ≠ 31 := fun h=> not_six_dense_at_thirty_one (h ▸ member)
  omega

theorem dSix_eq_thirty_two_iff : dSix = 32 ↔ SixDenseAt 32 := by
  let S : Set ℕ := {d | SixDenseAt d}
  have ne : S.Nonempty := ⟨30,six_dense_at_thirty⟩
  have b : BddAbove S := ⟨32,fun _ h=>six_dense_degree_le h⟩
  have member : SixDenseAt dSix := Nat.sSup_mem ne b
  constructor
  · intro h; exact h ▸ member
  · intro h
    exact Nat.le_antisymm (six_dense_degree_le member) (le_csSup b (show 32 ∈ S from h))

end MultiplicationBudget

#print axioms MultiplicationBudget.Upper.fails_same_degree_density
#print axioms MultiplicationBudget.dSix_eq_thirty_or_thirty_two
