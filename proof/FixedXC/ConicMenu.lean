module

public import FixedXC.ConicMenuStep
import Mathlib.Data.Fintype.Prod

/-! A finite menu of width equal to the dimension suffices simultaneously
for the entire positive cube section of a subspace. The dictionaries depend
only on the subspace, and their columns stay in it. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Dictionary Module

namespace Conic

variable {n w : ℕ} {V : Submodule ℝ (Fin n → ℝ)}

def count (n w : ℕ) := (max n 1) ^ (w-1)

theorem count_pos (n w : ℕ) : 0 < count n w :=
  Nat.pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right n 1))

def Covered (V : Submodule ℝ (Fin n → ℝ)) (w : ℕ) : Prop :=
  ∃ D : Fin (count n w) → Dict n w, (∀ i, Inside V (D i)) ∧
    ∀ x ∈ V, Box x → ∃ i, Reaches (D i) x

private theorem trivial_cover (w : ℕ) (h : ∀ x ∈ V, Box x → x = 0) : Covered V w := by
  refine ⟨fun _ ↦ zeroDict n w, fun _ ↦ inside_zero V w, fun x hx hb ↦ ?_⟩
  rw [h x hx hb]
  exact ⟨⟨0, count_pos n w⟩, reaches_zero _⟩

private theorem drop (hw : finrank ℝ V ≤ w+1) {u : Fin n → ℝ} (hu : u ∈ V)
    {i : Fin n} (hi : 0 < u i) : finrank ℝ (slice V i) ≤ w :=
  Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt (slice_lt hu hi)).trans_le hw)

private theorem line_cover (hw : finrank ℝ V ≤ 0+1)
    {u : Fin n → ℝ} (hu : u ∈ V) (hb : Box u) (ht : ∃ i, u i = 1) : Covered V 1 := by
  refine ⟨fun _ ↦ addPivot u hb (zeroDict n 0),
    fun _ ↦ inside_addPivot hu hb (inside_zero V _), fun x hx hbx ↦ ?_⟩
  obtain ⟨i, a, hi, ha, hy, _⟩ := subtract hu hb ht hx hbx
  have he : slice V i = ⊥ := Submodule.finrank_eq_zero.mp
    (Nat.eq_zero_of_le_zero (drop hw hu hi))
  rw [he, Submodule.mem_bot] at hy
  exact ⟨⟨0, count_pos n 1⟩, reaches_addPivot hb ha (by rw [hy]; exact reaches_zero _)⟩

private theorem branch {u : Fin n → ℝ} (hu : u ∈ V) (hb : Box u)
    (ht : ∃ i, u i = 1)
    (children : ∀ i, 0 < u i → Covered (slice V i) (w+1)) : Covered V (w+2) := by
  have each (i : Fin n) :
      ∃ D : Fin (count n (w+1)) → Dict n (w+1), (∀ j, Inside V (D j)) ∧
        (0 < u i → ∀ x ∈ slice V i, Box x → ∃ j, Reaches (D j) x) := by
    by_cases h : 0 < u i
    · obtain ⟨D, hD, he⟩ := children i h
      exact ⟨D, fun j k ↦ (Submodule.mem_inf.mp (hD j k)).1, fun _ ↦ he⟩
    · exact ⟨fun _ ↦ zeroDict n _, fun _ ↦ inside_zero V _, fun he ↦ (h he).elim⟩
  choose D hD he using each
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) ht.choose.isLt
  let e : Fin n × Fin (count n (w+1)) ≃ Fin (count n (w+2)) := by
    apply Fintype.equivFinOfCardEq
    simp only [Fintype.card_prod, Fintype.card_fin, count, max_eq_left hn, Nat.succ_sub_one]
    rw [pow_succ, Nat.mul_comm]
  refine ⟨fun j ↦ addPivot u hb (D (e.symm j).1 (e.symm j).2),
    fun _ ↦ inside_addPivot hu hb (hD _ _), fun x hx hbx ↦ ?_⟩
  obtain ⟨i, a, hi, ha, hy, hby⟩ := subtract hu hb ht hx hbx
  obtain ⟨j, hj⟩ := he i hi _ hy hby
  refine ⟨e (i, j), ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact reaches_addPivot hb ha hj

/-- Only the minimizing coordinate is needed at each step, and in dimension
one no branching remains. The base also handles a zero-dimensional ambient space. -/
theorem cover (V : Submodule ℝ (Fin n → ℝ)) (hw : finrank ℝ V ≤ w) : Covered V w := by
  induction w generalizing V with
  | zero =>
    apply trivial_cover
    intro x hx _
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hw), Submodule.mem_bot] at hx
    exact hx
  | succ w ih =>
    by_cases h : ∃ x ∈ V, Box x ∧ x ≠ 0
    · obtain ⟨x, hx, hbx, hne⟩ := h
      obtain ⟨u, hu, hb, ht⟩ := pivot hx hbx hne
      cases w with
      | zero => exact line_cover hw hu hb ht
      | succ w => exact branch hu hb ht (fun i hi ↦ ih _ (drop hw hu hi))
    · exact trivial_cover _ (fun x hx hb ↦ by_contra fun he ↦ h ⟨x, hx, hb, he⟩)

end Conic

/-- A menu of at most `(max n 1)^(w−1)` width-`w` dictionaries covers the entire
intersection of the subspace with the unit cube. Every column belongs to the
subspace and every readout coefficient lies in the unit interval. -/
theorem finite_conic_menu {n w : ℕ} (V : Submodule ℝ (Fin n → ℝ)) (hw : finrank ℝ V ≤ w) :
    ∃ D : Fin ((max n 1) ^ (w-1)) → Dict n w,
      (∀ i j, (fun k ↦ (D i k j).val) ∈ V) ∧
      ∀ x ∈ V, (∀ l, 0 ≤ x l ∧ x l ≤ 1) →
        ∃ i, ∃ a : Coef w, (∀ k, (a k).val ≤ 1) ∧ readout (D i) a = x :=
  Conic.cover V hw

theorem finite_conic_menu_finset {n w : ℕ} (V : Submodule ℝ (Fin n → ℝ))
    (hw : finrank ℝ V ≤ w) :
    ∃ T : Finset (Dict n w), T.Nonempty ∧ T.card ≤ (max n 1) ^ (w-1) ∧
      (∀ D ∈ T, ∀ j, (fun k ↦ (D k j).val) ∈ V) ∧
      ∀ x ∈ V, (∀ l, 0 ≤ x l ∧ x l ≤ 1) →
        ∃ D ∈ T, ∃ a : Coef w, (∀ k, (a k).val ≤ 1) ∧ readout D a = x := by
  classical
  obtain ⟨D, hi, hc⟩ := finite_conic_menu V hw
  let i : Fin ((max n 1) ^ (w-1)) := ⟨0, Conic.count_pos n w⟩
  refine ⟨Finset.univ.image D, ⟨_, Finset.mem_image_of_mem D (Finset.mem_univ i)⟩,
    Finset.card_image_le.trans (by simp), ?_, ?_⟩
  · intro E hE
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hE
    exact hi j
  · intro x hx hb
    obtain ⟨j, hj⟩ := hc x hx hb
    exact ⟨D j, Finset.mem_image_of_mem D (Finset.mem_univ _), hj⟩

end FixedXC
