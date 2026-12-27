module

public import PolygonXC.Basic

/-! Balancing nonnegative rows using complementary test columns. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC
variable {I J : Type} {r : ℕ}

/-- If every test has a complement up to a constant, the rows of the common
dictionary can be balanced to have the same sum, with no extra column.
For each used coordinate take a test witnessing its use, add the complement
and sum these nonnegative coefficient vectors. Unused coordinates may be zeroed. -/
theorem balance_width {M : I → J → ℝ} (h : Width M r)
    (hc : ∀ j, ∃ j' d, ∀ i, M i j + M i j' = d) :
    ∃ (U : I → Fin r → ℝ) (R : ℝ), (∀ i k, 0 ≤ U i k) ∧ (∀ i, ∑ k, U i k = R) ∧
      ∀ j, ∃ c : Fin r → ℝ, (∀ k, 0 ≤ c k) ∧ ∀ i, M i j = ∑ k, U i k * c k := by
  obtain ⟨U, hU, hV⟩ := h
  choose V hv he using hV
  have witness (k : Fin r) : ∃ (b : Fin r → ℝ) (d : ℝ),
      (∀ l, 0 ≤ b l) ∧ (∀ i, ∑ l, U i l * b l = d) ∧ (∀ j, 0 < V j k → 0 < b k) := by
    by_cases ha : ∃ j, 0 < V j k
    · obtain ⟨j, hj⟩ := ha
      obtain ⟨j', d, hd⟩ := hc j
      refine ⟨fun l ↦ V j l + V j' l, d, fun l ↦ add_nonneg (hv j l) (hv j' l),
        fun i ↦ ?_, fun _ _ ↦ add_pos_of_pos_of_nonneg hj (hv j' k)⟩
      simp only [mul_add, Finset.sum_add_distrib, ← he, hd]
    · exact ⟨0, 0, fun _ ↦ le_rfl, fun _ ↦ by simp, fun j hj ↦ (ha ⟨j, hj⟩).elim⟩
  choose b d hb hd hp using witness
  let a (k : Fin r) := ∑ l, b l k
  have ha (k) : 0 ≤ a k := Finset.sum_nonneg (fun l _ ↦ hb l k)
  have pos (j k) (hk : 0 < V j k) : 0 < a k :=
    (hp k j hk).trans_le (Finset.single_le_sum (fun l _ ↦ hb l k) (Finset.mem_univ k))
  refine ⟨fun i k ↦ U i k * a k, ∑ l, d l, fun i k ↦ mul_nonneg (hU i k) (ha k), ?_, ?_⟩
  · intro i
    simp only [a, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ ↦ hd l i)
  · intro j
    refine ⟨fun k ↦ V j k / a k, fun k ↦ div_nonneg (hv j k) (ha k), fun i ↦ ?_⟩
    rw [he]
    apply Finset.sum_congr rfl
    intro k _
    rcases (hv j k).eq_or_lt with hk | hk
    · simp [← hk]
    · rw [mul_assoc, mul_div_cancel₀ _ (pos j k hk).ne']

end FixedXC
