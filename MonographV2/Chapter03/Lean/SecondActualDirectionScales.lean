import SecondActualPrimeLocal

namespace MultiplicationBudget.BReflection.Semilinear
noncomputable section

/-- A nonzero maximizing coordinate belongs to the original field. -/
theorem exists_realizing_value_max {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) (c : K) (hc : c≠0) (s : Finset K) :
    ∃ a : K, (a=c ∨ a ∈ s) ∧ a≠0 ∧ V c ≤ V a ∧ ∀ z ∈ s, V z ≤ V a := by
  classical
  obtain ⟨a,ha,he⟩ := Finset.exists_max_image (insert c s) V (Finset.insert_nonempty _ _)
  have hl := he c (Finset.mem_insert_self _ _)
  have hn : a≠0 := by
    intro h
    rw [h,map_zero] at hl
    exact (_root_.map_ne_zero V).mpr hc (le_antisymm hl zero_le)
  exact ⟨a,Finset.mem_insert.mp ha,hn,hl,fun z hz => he z (Finset.mem_insert_of_mem hz)⟩

#print axioms exists_realizing_value_max
end
end MultiplicationBudget.BReflection.Semilinear
