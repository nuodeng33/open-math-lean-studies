module

public import TensorFrontiers.TR19.Menu.Shell
public import TensorFrontiers.TR19.Menu.Infinite
public import TensorFrontiers.TR19.Menu.Quadratic

/-!
# Explicit upper bounds for finite line budgets

The normalized boundary grid supplies a single fixed menu. Every
unit target has a maximizing tuple, and rounding that tuple loses only a
quadratic amount in the squared contraction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Menu

open Pencil StructureCompetition
open scoped RealInnerProductSpace

variable {d : ℕ} (n : Fin d → ℕ)

/-- Number of tuples on the cube boundaries, before discarding duplicates. -/
def budget (m : ℕ) : ℕ := ∏ i, ((2 * m + 1) ^ n i - (2 * m - 1) ^ n i)

/-- Explicit coefficient of the squared-error bound. -/
def menuConstant : ℕ := 2 ^ d * ∑ i, (n i - 1)

/-- The finite menu consisting of all normalized boundary directions. -/
def sampled (m : ℕ) : Finset (Direction n) := by
  classical
  exact (Shell.tuples n m).attach.image (fun y =>
    ⟨Grid.directions n y.val, Grid.inputs_unit n (Shell.mem_inputs n y.property)⟩)

theorem sampled_card (m : ℕ) (hm : 1 ≤ m) : (sampled n m).card ≤ budget n m := by
  classical
  unfold sampled
  apply Finset.card_image_le.trans
  rw [Finset.card_attach, Shell.card_tuples n hm]
  exact le_rfl

theorem sampled_nonempty (hn : ∀ i, 0 < n i) (m : ℕ) (hm : 1 ≤ m) :
    (sampled n m).Nonempty := by
  classical
  obtain ⟨x,hx⟩ := unitInputs_nonempty n hn
  obtain ⟨y,hy,-⟩ := Shell.near_inputs n hm hx
  exact Finset.image_nonempty.mpr ⟨⟨y,hy⟩,Finset.mem_attach _ _⟩

private theorem sampled_near {m : ℕ} (hm : 1 ≤ m) {x : Inputs n} (hx : unitInputs n x) :
    ∃ y ∈ sampled n m, 2 ^ d * ∑ i, vecSq (x i - y.val i) ≤
      (menuConstant n : ℝ) / (m : ℝ) ^ 2 := by
  classical
  obtain ⟨z,hz,herr⟩ := Shell.near_inputs n hm hx
  let y : Direction n := ⟨Grid.directions n z, Grid.inputs_unit n (Shell.mem_inputs n hz)⟩
  have hmem : y ∈ sampled n m :=
    Finset.mem_image.mpr ⟨⟨z,hz⟩, Finset.mem_attach _ _, rfl⟩
  refine ⟨y,hmem,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => herr i) (by positivity))
  rw [← Finset.sum_div, ← mul_div_assoc]
  unfold menuConstant
  push_cast
  exact le_rfl

variable (hn : ∀ i, 0 < n i)

include hn

theorem sampled_bound (m : ℕ) (hm : 1 ≤ m) :
    menuErr (S n) (K n) (sampled n m) (sampled_nonempty n hn m hm) ≤
      Real.sqrt (1 - tau n ^ 2 + (menuConstant n : ℝ) / (m : ℝ) ^ 2) := by
  apply (menuErr_le_iff _ (K_nonempty n hn) _ _ _ (K_compact n)).mpr
  intro T hT
  have hu := (mem_K n T).mp hT
  obtain ⟨x,hx,hmax⟩ := spectral_attained n hn T.ofLp
  obtain ⟨y,hy,herr⟩ := sampled_near n hm hx
  have hgap := (Rounding.error n hn hu hx y.property hmax).trans herr
  have hmin : tau n ≤ spectral n T.ofLp := by
    simpa [hu] using (tau_isGreatest n hn).1 T.ofLp
  have hle := (sq_le_sq₀ (tau_pos n hn).le (spectral_nonneg n hn _)).mpr hmin
  apply (Finset.inf'_le (fun z => strategyErr (S n) z T) hy).trans
  rw [strategy_error n hT, inner_atom]
  apply Real.sqrt_le_sqrt
  linarith

theorem W_bound (m j : ℕ) (hm : 1 ≤ m) (hj : budget n m ≤ j) :
    W (S n) (K n) j ≤ Real.sqrt (1 - tau n ^ 2 + (menuConstant n : ℝ) / (m : ℝ) ^ 2) :=
  (W_le_menuErr (S n) (K_compact n) (K_nonempty n hn) (sampled n m)
    (sampled_nonempty n hn m hm) ((sampled_card n m hm).trans hj)).trans (sampled_bound n hn m hm)

/-- The excess in squared worst error is at most `menuConstant n / m²`
once the budget includes the boundary grid of radius `m`. -/
theorem W_sq_error (m j : ℕ) (hm : 1 ≤ m) (hj : budget n m ≤ j) :
    W (S n) (K n) j ^ 2 - W_inf (S n) (K n) ^ 2 ≤
      (menuConstant n : ℝ) / (m : ℝ) ^ 2 := by
  let _ : Nonempty (Direction n) := direction_nonempty n hn
  have hj' : 1 ≤ j :=
    (Finset.one_le_card.mpr (sampled_nonempty n hn m hm)).trans ((sampled_card n m hm).trans hj)
  have hnn := (W_inf_nonneg (S n) (K_compact n) (K_nonempty n hn)).trans
    (StructureCompetition.W_inf_le_W (S n) (K_compact n) (K_nonempty n hn) (S_nonempty n) hj')
  have hpos : 0 ≤ 1 - tau n ^ 2 := sub_nonneg.mpr
    ((sq_le_one_iff_abs_le_one _).mpr ((abs_of_pos (tau_pos n hn)).trans_le (tau_le_one n hn)))
  have hsq := (Real.le_sqrt hnn (add_nonneg hpos (by positivity))).mp (W_bound n hn m j hm hj)
  rw [W_inf_eq n hn, Real.sq_sqrt hpos]
  linarith

end TensorFrontiers.TR19.Menu
