module

public import ActivationGeometry.Cells
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-! Bridge from exact integer cells to real closed intervals, with endpoints
removed only in the measure computation, not in the definition of remoteness. -/
@[expose] public section
namespace MultiplicationBudget.ActivationGeometry
open Finset ActivationGrowth MeasureTheory
noncomputable section

def halfCell (x : ℤ) : Set ℝ := Set.Ico (x:ℝ) ((x:ℝ)+1)

def wideHalf (V : Finset ℕ) : Set ℝ :=
  ⋃ k ∈ V, Set.Ico ((k:ℝ)-8) ((k:ℝ)+11)

def wideClosed (V : Finset ℕ) : Set ℝ :=
  ⋃ k ∈ V, Set.Icc ((k:ℝ)-8) ((k:ℝ)+11)

def shortClosed (k : ℕ) : Set ℝ :=
  Set.Icc ((k:ℝ)-2) ((k:ℝ)+1)

def realRemote (U H : Finset ℕ) : Finset ℕ := by
  classical
  exact (U \ H).filter fun k => ¬ shortClosed k ⊆ wideClosed H

def length (V : Finset ℕ) : ℝ := volume.real (wideClosed V)

lemma halfCover_eq (V : Finset ℕ) :
    wideHalf V = ⋃ x ∈ wideCover V, halfCell x := by
  ext y
  simp only [wideHalf,Set.mem_iUnion,halfCell,Set.mem_Ico,mem_wideCover]
  constructor
  · rintro ⟨k,hk,hlo,hhi⟩
    have h₁ : (k:ℤ)-8 ≤ ⌊y⌋ := Int.le_floor.mpr (by push_cast; exact hlo)
    have h₂ : ⌊y⌋ < (k:ℤ)+11 := Int.floor_lt.mpr (by push_cast; exact hhi)
    exact ⟨⌊y⌋,⟨k,hk,mem_Ico.mpr ⟨h₁,h₂⟩⟩,Int.floor_le _,Int.lt_floor_add_one _⟩
  · rintro ⟨x,⟨k,hk,hx⟩,hlo,hhi⟩
    change x ∈ Ico ((k:ℤ)-8) ((k:ℤ)+11) at hx
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
    have h₃ : x+1 ≤ (k:ℤ)+11 := by omega
    have h₁' : (k:ℝ)-8 ≤ (x:ℝ) := by exact_mod_cast h₁
    have h₃' : (x:ℝ)+1 ≤ (k:ℝ)+11 := by exact_mod_cast h₃
    exact ⟨k,hk,h₁'.trans hlo,hhi.trans_le h₃'⟩

lemma halfCell_disjoint {x z : ℤ} (h : x ≠ z) : Disjoint (halfCell x) (halfCell z) := by
  rw [Set.disjoint_left]
  intro y hy hz
  change (x:ℝ) ≤ y ∧ y < (x:ℝ)+1 at hy
  change (z:ℝ) ≤ y ∧ y < (z:ℝ)+1 at hz
  rcases lt_or_gt_of_ne h with h | h
  · have h' : x+1 ≤ z := by omega
    have h'' : (x:ℝ)+1 ≤ (z:ℝ) := by exact_mod_cast h'
    linarith
  · have h' : z+1 ≤ x := by omega
    have h'' : (z:ℝ)+1 ≤ (x:ℝ) := by exact_mod_cast h'
    linarith

lemma halfCover_volume (V : Finset ℕ) :
    volume (wideHalf V) = (wideCover V).card := by
  rw [halfCover_eq,measure_biUnion_finset]
  · simp [halfCell,Real.volume_Ico]
  · intro x _ z _ h
    exact halfCell_disjoint h
  · intro x _
    exact measurableSet_Ico

lemma closed_volume (V : Finset ℕ) :
    volume (wideClosed V) = (wideCover V).card := by
  have h : wideHalf V =ᵐ[volume] wideClosed V :=
    ae_eq_set_biUnion V.finite_toSet.countable (fun k _ => Ico_ae_eq_Icc)
  rw [← measure_congr h,halfCover_volume]

theorem length_eq_card (V : Finset ℕ) : length V = (wideCover V).card := by
  rw [length,measureReal_def,closed_volume]
  simp

lemma short_subset_iff (H : Finset ℕ) (k : ℕ) :
    shortClosed k ⊆ wideClosed H ↔ shortUnitCells k ⊆ wideCover H := by
  constructor
  · intro h x hx
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hx
    have hlo' : (k:ℝ)-2 ≤ (x:ℝ) := by exact_mod_cast hlo
    have hhi' : (x:ℝ)+1 ≤ (k:ℝ)+1 := by
      exact_mod_cast (show x+1 ≤ (k:ℤ)+1 by omega)
    have hxmid : (x:ℝ)+1/2 ∈ shortClosed k := by
      change (k:ℝ)-2 ≤ (x:ℝ)+1/2 ∧ (x:ℝ)+1/2 ≤ (k:ℝ)+1
      constructor <;> linarith
    have hm := h hxmid
    simp only [wideClosed,Set.mem_iUnion,Set.mem_Icc] at hm
    obtain ⟨j,hj,hjlo,hjhi⟩ := hm
    refine mem_wideCover.mpr ⟨j,hj,mem_Ico.mpr ⟨?_,?_⟩⟩
    · by_contra hneg
      have hh : x+1 ≤ (j:ℤ)-8 := by omega
      have hh' : (x:ℝ)+1 ≤ (j:ℝ)-8 := by exact_mod_cast hh
      linarith
    · by_contra hneg
      have hh : (j:ℤ)+11 ≤ x := by omega
      have hh' : (j:ℝ)+11 ≤ (x:ℝ) := by exact_mod_cast hh
      linarith
  · intro h y hy
    change (k:ℝ)-2 ≤ y ∧ y ≤ (k:ℝ)+1 at hy
    by_cases hyright : y = (k:ℝ)+1
    · have hkcell : (k:ℤ) ∈ shortUnitCells k := by
        simp [shortUnitCells]
      obtain ⟨j,hj,hk⟩ := mem_wideCover.mp (h hkcell)
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hk
      have hlo' : (j:ℝ)-8 ≤ (k:ℝ) := by exact_mod_cast hlo
      have hhi' : (k:ℝ)+1 ≤ (j:ℝ)+11 := by
        exact_mod_cast (show (k:ℤ)+1 ≤ (j:ℤ)+11 by omega)
      simp only [wideClosed,Set.mem_iUnion,Set.mem_Icc]
      exact ⟨j,hj,by linarith,by linarith⟩
    · have h₁ : (k:ℤ)-2 ≤ ⌊y⌋ := Int.le_floor.mpr (by push_cast; exact hy.1)
      have h₂ : ⌊y⌋ < (k:ℤ)+1 := Int.floor_lt.mpr (by push_cast; exact lt_of_le_of_ne hy.2 hyright)
      obtain ⟨j,hj,hx⟩ := mem_wideCover.mp (h (mem_Ico.mpr ⟨h₁,h₂⟩))
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hx
      have hlo' : (j:ℝ)-8 ≤ (⌊y⌋:ℤ) := by exact_mod_cast hlo
      have hhi' : (⌊y⌋:ℤ)+1 ≤ (j:ℝ)+11 := by
        exact_mod_cast (show ⌊y⌋+1 ≤ (j:ℤ)+11 by omega)
      simp only [wideClosed,Set.mem_iUnion,Set.mem_Icc]
      exact ⟨j,hj,hlo'.trans (Int.floor_le _),(Int.lt_floor_add_one _).le.trans hhi'⟩

theorem realRemote_eq (U H : Finset ℕ) : realRemote U H = remote U H := by
  ext k
  simp [realRemote,remote,short_subset_iff]

theorem length_loss (U H V : Finset ℕ) :
    length H - 19*((H \ V).card:ℝ) +
      (1/3:ℝ)*((V ∩ realRemote U H).card:ℝ) ≤ length V := by
  simpa only [length_eq_card,realRemote_eq] using coverage_loss U H V

theorem section4_length_price (r : ℕ → ℝ) {U H : Finset ℕ}
    (hH : H ⊆ U) (hr : ∀ k ∈ U, 0 ≤ r k) :
    sizePrice r U length ≤ (2:ℝ)^(-length H)*Real.exp
      (((2:ℝ)^19)*(∑ k ∈ H, WeightedActivation.off r k) -
        (1-(2:ℝ)^(-(1/3:ℝ)))*(∑ k ∈ realRemote U H, WeightedActivation.on r k)) := by
  have hR : realRemote U H ⊆ U := by rw [realRemote_eq]; exact remote_subset U H
  exact section4_price r hH hR hr length (length H) (fun V _ => length_loss U H V)

end
end MultiplicationBudget.ActivationGeometry
