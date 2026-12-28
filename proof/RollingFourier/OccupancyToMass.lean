module
public import RollingFourier.ForbiddenPairs

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]

/-- Exact retained empirical set mass: number of retained positions
taking a value in U, divided by retained list length. -/
theorem retained_setMass_count (S : Finset A) (_hp : 0 < S.card)
    (x : A → ℤ) (U : Finset ℤ) :
    setMass (retainedWeight S) x U =
      ((S.filter fun i => x i ∈ U).card:ℝ)/S.card := by
  classical
  unfold setMass retainedWeight
  simp_rw [show ∀ i : A, (if x i ∈ U then (if i ∈ S then 1/(S.card:ℝ) else 0) else 0) =
    if i ∈ S ∧ x i ∈ U then 1/(S.card:ℝ) else 0 from by
      intro i
      by_cases hi : i ∈ S <;> by_cases hu : x i ∈ U <;> simp [hi,hu]]
  rw [← sum_filter]
  rw [show univ.filter (fun i => i ∈ S ∧ x i ∈ U) = S.filter (fun i => x i ∈ U) from by ext i; simp]
  rw [sum_const,nsmul_eq_mul,mul_one_div]

/-- Pass from exclusion of a bad 16b-position occupancy event on the
whole supplied list to the actual retained sublist. If U has even fewer
than b values the same event excludes 16b selected positions in U.
No independence of the retained positions is assumed. -/
theorem occupancy_to_retained_mass (S : Finset A) (hp : 0 < S.card)
    (x : A → ℤ) (U : Finset ℤ) (b : ℕ) (hb : U.card ≤ b)
    (hgood : ¬ ∃ J : Finset A, J.card = 16*b ∧ (J.image x).card ≤ b) :
    setMass (retainedWeight S) x U ≤ 16*(b:ℝ)/S.card := by
  classical
  have H : (S.filter fun i => x i ∈ U).card < 16*b := by
    by_contra! h
    obtain ⟨J,hJ,hcard⟩ := exists_subset_card_eq h
    have hsub : J.image x ⊆ U := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.1 ha
      exact (mem_filter.1 (hJ hi)).2
    exact hgood ⟨J,hcard,(card_le_card hsub).trans hb⟩
  rw [retained_setMass_count S hp x U]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast H.le

/-- Choose b=max(|U|,b₀) where b₀ handles the paper's small sets.
The empirical set bound for every such U follows simultaneously, with
the concrete numerator 16(|U|+b₀). -/
theorem all_small_sets_retained (S : Finset A) (hp : 0 < S.card)
    (x : A → ℤ) (b₀ bmax : ℕ) (hbmax : b₀ ≤ bmax)
    (hgood : ∀ b, b₀ ≤ b → b ≤ bmax →
      ¬ ∃ J : Finset A, J.card = 16*b ∧ (J.image x).card ≤ b) :
    ∀ U : Finset ℤ, U.card ≤ bmax →
      setMass (retainedWeight S) x U ≤ 16*((U.card:ℝ)+b₀)/S.card := by
  intro U hU
  let b := max U.card b₀
  have H := occupancy_to_retained_mass S hp x U b (le_max_left _ _)
    (hgood b (le_max_right _ _) (max_le hU hbmax))
  refine H.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast (show max U.card b₀ ≤ U.card+b₀ from max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

end
end MultiplicationBudget.RollingFourier
