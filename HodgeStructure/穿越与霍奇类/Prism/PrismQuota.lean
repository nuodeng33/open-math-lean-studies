import PrismFill
namespace Sections
open Module Submodule
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem choose_inside (T : Submodule K V) {n : ℕ} (h : n ≤ finrank K T) :
    ∃ U : Submodule K V, U ≤ T ∧ finrank K U = n := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank h
  let W := Submodule.span K (Set.range v)
  refine ⟨W.map T.subtype,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rw [finrank_map_subtype_eq]
    simpa using finrank_span_eq_card hv

theorem quota [FiniteDimensional K V] (T : Submodule K V) {n : ℕ}
    (h : n ≤ finrank K V + finrank K T) :
    ∃ U B : Submodule K V, U ≤ T ∧ U ≤ B ∧ jNeed (stock U B) = n := by
  by_cases hn : n ≤ finrank K V
  · obtain ⟨B,_,he⟩ := choose_inside (⊤ : Submodule K V)
      (show n ≤ finrank K (⊤ : Submodule K V) by rwa [finrank_top])
    exact ⟨⊥,B,bot_le,bot_le,by rw [stock_value,finrank_bot,he,zero_add]⟩
  · obtain ⟨U,hu,he⟩ := choose_inside T
      (show n - finrank K V ≤ finrank K T by omega)
    exact ⟨U,⊤,hu,le_top,by rw [stock_value,finrank_top,he]; omega⟩

end
end Sections
