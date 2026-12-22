module

public import ShiftProfiles.Prefix

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule ReverseBounds BudgetAsymptotics.Circuit

variable {K : Type} [Field K] [CharZero K] {P : Route K} {b n t i j : ℕ}
  {J : Finset ℕ} {W : Space K} {x : ℕ → K[X]} {Γ : ℕ → Finset K}

/-- The gate positions whose product rows survive right-echelon elimination. -/
def pool (J : Finset ℕ) (t : ℕ) := (Finset.range t).filter fun i => i+2 ∉ J

lemma pool_mem : i ∈ pool J t ↔ i < t ∧ i+2 ∉ J := by simp [pool]

structure Rows (P : Route K) (W : Space K) (t : ℕ) (J : Finset ℕ)
    (x : ℕ → K[X]) (Γ : ℕ → Finset K) : Prop where
  mem : ∀ i ∈ pool J t, x i ∈ W
  cost : ∀ i ∈ pool J t, (Γ i).card ≤ (prior J (i+2)).card
  varies : ∀ i ∈ pool J t, ∀ d ∈ P.freeze ⊤ i, (∀ a ∈ Γ i, d a = 0) →
    vary d (x i) = vary d (P.product i)

theorem make_rows (ord : ordered P W t J) : ∃ x Γ, Rows P W t J x Γ := by
  classical
  have one (i : ℕ) : ∃ w : K[X], ∃ A : Finset K, i ∈ pool J t →
      w ∈ W ∧ A.card ≤ (prior J (i+2)).card ∧
        ∀ d ∈ P.freeze ⊤ i, (∀ a ∈ A, d a = 0) → vary d w = vary d (P.product i) := by
    by_cases good : i ∈ pool J t
    · obtain ⟨lt,ok⟩ := pool_mem.mp good
      have hit := ord.earlier _ (Finset.mem_range.mpr (by omega)) ok
      obtain ⟨w,hw,u,hu,eq⟩ := Submodule.mem_sup.mp hit
      rw [register] at eq
      obtain ⟨c,hc⟩ := (mem_span_image_finset_iff_exists_fun' K).mp hu
      refine ⟨w,(prior J (i+2)).image c,fun _ => ⟨hw,Finset.card_image_le,?_⟩⟩
      intro d fixed kills
      rw [←eq,vary_add,←hc,vary_sum]
      have zero (j : ℕ) (hj : j ∈ prior J (i+2)) :
          vary d (c j • register P j) = 0 := by
        rw [vary_smul,register_fixed fixed (Finset.mem_filter.mp hj).2,
          kills _ (Finset.mem_image_of_mem c hj),zero_smul,smul_zero,add_zero]
      rw [Finset.sum_eq_zero zero,add_zero]
    exact ⟨0,∅,fun hi => (good hi).elim⟩
  choose x Γ h using one
  exact ⟨x,Γ,fun i hi => (h i hi).1,fun i hi => (h i hi).2.1,fun i hi => (h i hi).2.2⟩

lemma Rows.contains (h : Rows P W t J x Γ) {B : Finset ℕ} (le : B ⊆ pool J t) :
    collect x B ≤ W := collected fun i hi => h.mem i (le hi)

end
end MultiplicationBudget.ShiftProfiles
