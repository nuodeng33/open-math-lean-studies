import QuarterRankGeometry

/-! The rank of a coordinate set in the algebraic independence matroid
is its transcendence degree. All statements concern arbitrary field points. -/
namespace MultiplicationBudget.BReflection.SourceDimension
open Set QuarterRank
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

variable {E : Type} [Field E] [Algebra ℚ E]

theorem rank_control {S T : Set E}
    (h : ∀ x ∈ S, x ∈ IntermediateField.adjoin ℚ T) :
    trRank S ≤ trRank T := by
  let M := AlgebraicIndependent.matroid ℚ E
  have hs : S ⊆ M.closure T := fun x hx => adjoin_in_closure (h x hx)
  exact (M.eRk_mono hs).trans_eq (M.eRk_closure_eq T)

theorem independent_in {S : Set E} {n : ℕ} (h : (n : ℕ∞) ≤ trRank S) :
    ∃ y : Fin n → E, AlgebraicIndependent ℚ y ∧ ∀ j, y j ∈ S := by
  obtain ⟨I,hI,i,card⟩ := Matroid.le_eRk_iff.mp h
  let := (finite_of_encard_eq_coe card).fintype
  have eq : Fintype.card I = n := by
    rw [← ENat.card_coe_set_eq,ENat.card_eq_coe_fintype_card] at card
    exact_mod_cast card
  let e := Fintype.equivFinOfCardEq eq
  have hi : AlgebraicIndependent ℚ (Subtype.val : I → E) :=
    AlgebraicIndependent.matroid_indep_iff.mp i
  exact ⟨Subtype.val ∘ e.symm,hi.comp _ e.symm.injective,fun j => hI (e.symm j).property⟩

theorem at_most {r : ℕ∞} {n : ℕ} (h : ¬ (↑(n+1 : ℕ) : ℕ∞) ≤ r) : r ≤ n := by
  induction r using ENat.recTopCoe with
  | top => exact (h le_top).elim
  | coe r =>
    rw [ENat.natCast_le_natCast] at h ⊢
    omega

def firstSlots (n : ℕ) (z : Fin 31 → E) : Set E := {x | ∃ i, i.val < n ∧ z i = x}

theorem firstSlots_le {n : ℕ} {z : Fin 31 → E} {T : Set E}
    (h : ∀ i : Fin 31, i.val < n → z i ∈ IntermediateField.adjoin ℚ T) :
    trRank (firstSlots n z) ≤ trRank T :=
  rank_control fun _ ⟨i,hi,e⟩ => e ▸ h i hi

omit [Field E] [Algebra ℚ E] in
theorem firstSlots_mem {n : ℕ} {z : Fin 31 → E} {i : Fin 31} (hi : i.val < n) :
    z i ∈ firstSlots n z := ⟨i,hi,rfl⟩

#print axioms rank_control
#print axioms independent_in
#print axioms at_most
end
end MultiplicationBudget.BReflection.SourceDimension
