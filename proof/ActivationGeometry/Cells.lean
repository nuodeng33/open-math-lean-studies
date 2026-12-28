module

public import ActivationGrowth.Intervals
public import Mathlib.Data.Finset.Prod

/-! Exact integer unit cells for the intervals in WEIGHTED-FOURIER §4.
The length bridge is separate from this combinatorial argument. -/
@[expose] public section
namespace MultiplicationBudget.ActivationGeometry
open Finset ActivationGrowth
noncomputable section

def wideCover (V : Finset ℕ) : Finset ℤ := V.biUnion wideUnitCells

def remote (U H : Finset ℕ) : Finset ℕ :=
  (U \ H).filter fun k => ¬ shortUnitCells k ⊆ wideCover H

lemma mem_wideCover {x : ℤ} {V : Finset ℕ} :
    x ∈ wideCover V ↔ ∃ k ∈ V, x ∈ wideUnitCells k := by
  simp [wideCover]

lemma short_subset_wide (k : ℕ) : shortUnitCells k ⊆ wideUnitCells k := by
  intro x hx
  simp only [shortUnitCells, mem_Ico] at hx
  simp only [wideUnitCells, mem_Ico]
  omega

lemma wideCover_card_le (V : Finset ℕ) : (wideCover V).card ≤ 19 * V.card := by
  induction V using Finset.induction_on with
  | empty => simp [wideCover]
  | @insert k V hk ih =>
    rw [wideCover, biUnion_insert, card_insert_of_notMem hk]
    calc
      (wideUnitCells k ∪ V.biUnion wideUnitCells).card
          ≤ (wideUnitCells k).card + (V.biUnion wideUnitCells).card := card_union_le _ _
      _ ≤ 19 * (V.card + 1) := by
        rw [wideUnitCells_card]
        change (wideCover V).card ≤ _ at ih
        change 19 + (wideCover V).card ≤ _
        omega

lemma lost_cells_subset (H V : Finset ℕ) :
    wideCover H \ wideCover V ⊆ wideCover (H \ V) := by
  intro x hx
  obtain ⟨hxH,hxV⟩ := mem_sdiff.mp hx
  obtain ⟨k,hk,hxk⟩ := mem_wideCover.mp hxH
  refine mem_wideCover.mpr ⟨k,mem_sdiff.mpr ⟨hk,?_⟩,hxk⟩
  intro h
  exact hxV (mem_wideCover.mpr ⟨k,h,hxk⟩)

lemma thick_loss (H V : Finset ℕ) :
    (wideCover H \ wideCover V).card ≤ 19 * (H \ V).card :=
  (card_le_card (lost_cells_subset H V)).trans (wideCover_card_le (H \ V))

lemma remote_witness {U H V : Finset ℕ} {k : ℕ} (hk : k ∈ V ∩ remote U H) :
    ∃ x ∈ wideCover V \ wideCover H, x ∈ shortUnitCells k := by
  obtain ⟨hkV,hkR⟩ := mem_inter.mp hk
  have hsub := (mem_filter.mp hkR).2
  classical
  by_contra hn
  apply hsub
  intro x hx
  by_contra h
  exact hn ⟨x,mem_sdiff.mpr ⟨mem_wideCover.mpr ⟨k,hkV,short_subset_wide k hx⟩,h⟩,hx⟩

/-- A selected outside cell can represent at most three active remote buckets,
because k lies in its cell translated by 0, 1, or 2. -/
lemma remote_credit (U H V : Finset ℕ) :
    (V ∩ remote U H).card ≤ 3 * (wideCover V \ wideCover H).card := by
  classical
  let D := wideCover V \ wideCover H
  let S := V ∩ remote U H
  let chooseCell (k : ℕ) : ℤ :=
    if hk : k ∈ S then Classical.choose (remote_witness hk) else 0
  have hc (k : ℕ) (hk : k ∈ S) : chooseCell k ∈ D ∧ chooseCell k ∈ shortUnitCells k := by
    simp only [chooseCell, dite_eq_left hk]
    exact Classical.choose_spec (remote_witness hk)
  let code (k : ℕ) : ℤ × ℤ := (chooseCell k, (k : ℤ) - chooseCell k)
  let T : Finset (ℤ × ℤ) := D ×ˢ (Icc (0 : ℤ) 2)
  have hcmap : Set.MapsTo code (S : Set ℕ) (T : Set (ℤ × ℤ)) := by
    intro k hk
    have h := hc k (mem_coe.mp hk)
    change (chooseCell k, (k : ℤ) - chooseCell k) ∈ T
    simp only [T,mem_product,mem_Icc]
    refine ⟨h.1,?_⟩
    have hh := h.2
    simp only [shortUnitCells,mem_Ico] at hh
    omega
  have hinj : (S : Set ℕ).InjOn code := by
    intro a _ b _ hab
    have h₁ := congrArg Prod.fst hab
    have h₂ := congrArg Prod.snd hab
    simp only [code] at h₁ h₂
    omega
  have h := card_le_card_of_injOn code hcmap hinj
  change S.card ≤ (D ×ˢ (Icc (0 : ℤ) 2)).card at h
  rw [card_product,Int.card_Icc] at h
  change S.card ≤ D.card * 3 at h
  change S.card ≤ 3 * D.card
  omega

/-- The actual finite-cell analogue of the pointwise length loss in §4. -/
theorem coverage_loss (U H V : Finset ℕ) :
    ((wideCover H).card:ℝ) - 19*((H \ V).card:ℝ)
        + (1/3:ℝ)*((V ∩ remote U H).card:ℝ) ≤ (wideCover V).card := by
  have h₁ := thick_loss H V
  have h₂ := remote_credit U H V
  have h₃ := card_sdiff_add_card_inter (wideCover H) (wideCover V)
  have h₄ := card_sdiff_add_card_inter (wideCover V) (wideCover H)
  rw [inter_comm (wideCover V) (wideCover H)] at h₄
  have h₁' : ((wideCover H \ wideCover V).card:ℝ) ≤ 19*((H \ V).card:ℝ) := by
    exact_mod_cast h₁
  have h₂' : ((V ∩ remote U H).card:ℝ) ≤ 3*((wideCover V \ wideCover H).card:ℝ) := by
    exact_mod_cast h₂
  have h₃' : ((wideCover H \ wideCover V).card:ℝ) + ((wideCover H ∩ wideCover V).card:ℝ) = (wideCover H).card := by
    exact_mod_cast h₃
  have h₄' : ((wideCover V \ wideCover H).card:ℝ) + ((wideCover H ∩ wideCover V).card:ℝ) = (wideCover V).card := by
    exact_mod_cast h₄
  linarith

lemma remote_subset (U H : Finset ℕ) : remote U H ⊆ U := by
  intro k hk
  exact (mem_sdiff.mp (mem_filter.mp hk).1).1

/-- The previously accepted expectation lemma now needs no pointwise loss
hypothesis for this concrete wide-cell model. -/
theorem section4_cell_price (r : ℕ → ℝ) {U H : Finset ℕ}
    (hH : H ⊆ U) (hr : ∀ k ∈ U, 0 ≤ r k) :
    sizePrice r U (fun V => (wideCover V).card) ≤
      (2:ℝ)^(-((wideCover H).card:ℝ))*Real.exp
      (((2:ℝ)^19)*(∑ k ∈ H, WeightedActivation.off r k) -
        (1-(2:ℝ)^(-(1/3:ℝ)))*(∑ k ∈ remote U H, WeightedActivation.on r k)) :=
  section4_price r hH (remote_subset U H) hr _ _ (fun V _ => coverage_loss U H V)

end
end MultiplicationBudget.ActivationGeometry
