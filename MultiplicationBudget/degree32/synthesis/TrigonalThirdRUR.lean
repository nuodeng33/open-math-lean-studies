import Mathlib.Tactic

namespace MF25.TrigonalThirdRUR

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

/-- Linear-in-t coefficient of the product of (g_i + t h_i). -/
noncomputable def adjTrace (g h : ι → F) : F :=
  ∑ i, h i * ∏ j ∈ Finset.univ.erase i, g j

theorem simple_value (g h : ι → F) (k : ι) (hk : g k=0) :
    adjTrace g h = h k * ∏ j ∈ Finset.univ.erase k, g j := by
  unfold adjTrace
  apply Finset.sum_eq_single k
  · intro i _ hne
    have hmem : k ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
    rw [Finset.prod_eq_zero hmem hk, mul_zero]
  · simp

theorem simple_coordinate (g h : ι → F) (k : ι) (hk : g k=0)
    (others : ∀ i, i≠k → g i≠0) :
    adjTrace g h / adjTrace g (fun _ => 1) = h k := by
  have hn : ∏ j ∈ Finset.univ.erase k, g j ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact others j (Finset.mem_erase.mp hj).1
  rw [simple_value g h k hk, simple_value g (fun _ => 1) k hk]
  simp [hn]

#print axioms simple_value
#print axioms simple_coordinate
end MF25.TrigonalThirdRUR
