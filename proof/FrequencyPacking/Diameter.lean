module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section
namespace MultiplicationBudget.FrequencyPacking
open Finset MeasureTheory Set Filter
noncomputable section

variable {A B : Set ℝ} {a b L M : ℝ} {k j : ℕ} {U : Finset ℕ}

def length (L : ℝ) (j : ℕ) := L / (2:ℝ)^j

lemma half (L : ℝ) (j : ℕ) : length L (j+1) = length L j / 2 := by
  rw [length,length,pow_succ,div_div]

lemma volume_bound (box : A ⊆ Set.Icc a (a+L)) (pos : 0 ≤ L) : volume.real A ≤ L := by
  apply (measureReal_mono box).trans
  rw [Real.volume_real_Icc,add_sub_cancel_left,max_eq_left pos]

lemma narrow (diam : ∀ x ∈ A, ∀ y ∈ A, |x-y| ≤ L) :
    ∃ b, A ⊆ Set.Icc b (b+L) := by
  rcases A.eq_empty_or_nonempty with rfl|nonempty
  · exact ⟨0,Set.empty_subset _⟩
  obtain ⟨u,hu⟩ := nonempty
  have lower (x : ℝ) (hx : x ∈ A) : x-L ∈ lowerBounds A := by
    intro y hy
    linarith only [(abs_sub_le_iff.mp (diam _ hx _ hy)).1]
  have bound : BddBelow A := ⟨u-L,lower u hu⟩
  refine ⟨sInf A,fun x hx => ⟨csInf_le bound hx,?_⟩⟩
  exact sub_le_iff_le_add.mp (le_csInf ⟨u,hu⟩ (lower _ hx))

def Excludes (A : Set ℝ) (L : ℝ) (j : ℕ) :=
  ∀ x ∈ A, ∀ y ∈ A, |x-y| ≤ length L j → |x-y| ≤ length L (j+1)

lemma Excludes.subset (h : Excludes A L j) (sub : B ⊆ A) : Excludes B L j :=
  fun x hx y hy => h x (sub hx) y (sub hy)

lemma Excludes.narrower (h : Excludes A L j) (box : A ⊆ Set.Icc a (a+length L j)) :
    ∃ b, A ⊆ Set.Icc b (b+length L (j+1)) := by
  apply narrow
  intro x hx y hy
  apply h x hx y hy
  obtain ⟨xl,xu⟩ := box hx
  obtain ⟨yl,yu⟩ := box hy
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

end
end MultiplicationBudget.FrequencyPacking
