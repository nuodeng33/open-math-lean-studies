module

public import TensorFrontiers.TR10.Cubic.Normalize.Stress

/-! The common-neighbor bound localizes square stresses on a closed star. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {p : κ → α → ℂ} {c : κ → ℂ} {V : Submodule ℂ (α → ℂ)}
    {S : Finset κ} {N : Finset α}

/-- Vertices outside the closed star have at most three incident neighbors
inside it. This follows from the common-neighbor bound for the graph. -/
def External (p : κ → α → ℂ) (N : Finset α) : Prop :=
  ∀ i ∉ N, (N.filter (shares p i)).card ≤ 3

def VanishesOff (p : κ → α → ℂ) (c y : κ → ℂ) (N : Finset α) : Prop :=
  ∀ i ∉ N, ∀ j, squareMap p c y i j = 0

def NullOutside (p : κ → α → ℂ) (c y : κ → ℂ) (S : Finset κ) : Prop :=
  ∀ x z : α → ℂ, (∀ t ∈ S, p t ⬝ᵥ x = 0) → (∀ t ∈ S, p t ⬝ᵥ z = 0) →
    (∑ t ∈ Sᶜ, c t * y t * (p t ⬝ᵥ x) * (p t ⬝ᵥ z)) = 0

omit [DecidableEq κ] [Fintype α] [DecidableEq α] in
theorem square_sym (p : κ → α → ℂ) (c y : κ → ℂ) (i j : α) :
    squareMap p c y i j = squareMap p c y j i := by
  simp only [squareMap_apply]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

omit [DecidableEq κ] [Fintype α] [DecidableEq α] in
theorem as_squares (p : κ → α → ℂ) (c y : κ → ℂ) :
    squareMap p c y ∈ squares p := by
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨fun t => c t * y t, ?_⟩
  funext i j
  simp only [squareMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq, mul_assoc]

omit [Fintype κ] [DecidableEq κ] in
theorem Region.outside (h : Region p S N) {j : α} (hj : j ∉ N) {t : κ} (ht : t ∈ S) :
    p t j = 0 :=
  not_not.mp fun he => hj ((h.cover j).mpr ⟨t, ht, he⟩)

theorem localize (ht : Tetra p V) (h : Region p S N) (hE : External p N)
    {y : κ → ℂ} (hy : NullOutside p c y S) : VanishesOff p c y N := by
  have ha (i : α) (hi : i ∉ N) (t : κ) (ht : t ∈ S) :
      p t ⬝ᵥ Pi.single i 1 = 0 := by rw [dotProduct_single_one, h.outside hi ht]
  have hblock (i j : α) (hi : i ∉ N) (hj : j ∉ N) : squareMap p c y i j = 0 := by
    have he := hy _ _ (ha i hi) (ha j hj)
    simp only [dotProduct_single_one] at he
    rw [squareMap_apply, ← he]
    symm
    apply Finset.sum_subset (subset_univ _)
    intro t _ hnot
    rw [h.outside hi (by simpa using hnot)]
    simp
  intro i hi j
  obtain ⟨hv, hedge⟩ := ht.properties (as_squares p c y)
  have hsub : supp (squareMap p c y i) ⊆ N.filter (shares p i) := by
    intro k hk
    have hne := in_supp.mp hk
    have hnk : k ∈ N := by
      by_contra hn
      exact hne (hblock _ _ hi hn)
    exact mem_filter.mpr ⟨hnk, hedge i k hne⟩
  by_contra hne
  have hz : squareMap p c y i ≠ 0 := fun hh => hne (congrFun hh j)
  have hle := (Finset.card_le_card hsub).trans (hE i hi)
  have hm := ht.minimum _ (hv i) hz
  omega

omit [DecidableEq κ] in
theorem variation_local {i : α} (h : Region p S N)
    (hs : ∀ t, t ∈ S ↔ p t i ≠ 0)
    (A : κ → α → ℂ)
    (sym : ∀ j k, tri c A p p i j k = tri c A p p k j i) :
    VanishesOff p c (fun t => A t i) N := by
  intro j hj k
  change tri c A p p i j k = 0
  rw [sym, tri]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t ∈ S
  · rw [h.outside hj ht]
    simp
  have he : p t i = 0 := not_not.mp fun hv => ht ((hs t).mpr hv)
  simp [he]

end TensorFrontiers.TR10.Cubic.Normalize
