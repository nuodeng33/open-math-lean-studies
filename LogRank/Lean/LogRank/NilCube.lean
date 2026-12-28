module

public import LogRank.NilCubeBasic

/-! Inclusion-exclusion on the vertices removes every word missing a letter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset Jet Compression

variable {Z : Type} [DecidableEq Z] {D : ℕ} {τ R a : ℝ}

private theorem word_value (R τ : ℝ) (x : Finset Z) (l : List Z) :
    (l.map (R • nodes Z τ x)).prod =
      if l.toFinset ⊆ x then (R * τ) ^ l.length else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.toFinset_cons, insert_subset_iff,
      List.length_cons, pow_succ', Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ x
    · simp [nodes_of_mem hi, hi, mul_ite]
    simp [nodes_of_notMem hi, hi]

variable [Fintype Z]

private theorem cube_weight (S : Finset Z) :
    (∑ y : Finset Z, if y ⊆ S then (-1 : ℝ) ^ y.card else 0) =
      if S = ∅ then 1 else 0 := by
  rw [← sum_filter, show univ.filter (fun y => y ⊆ S) = S.powerset by ext; simp]
  have he : (∑ y ∈ S.powerset, (-1 : ℝ) ^ y.card) = ∏ _i ∈ S, (1 + (-1 : ℝ)) := by
    rw [prod_one_add]
    simp
  rw [he]
  by_cases h : S = ∅
  · simp [h]
  simp [prod_const, zero_pow (mt card_eq_zero.mp h), h]

private def cubeTensor (r : ℝ) (w : Key Z D) : ℝ :=
  if w.val.toFinset = univ then r ^ w.val.length else 0

private theorem select_cube (R τ : ℝ) (w : Key Z D) :
    (∑ y : Finset Z, (-1 : ℝ) ^ y.card * Jet.eval (R • nodes Z τ yᶜ) w) =
      cubeTensor (R * τ) w := by
  calc
    _ = ∑ y : Finset Z, (if y ⊆ w.val.toFinsetᶜ then (-1 : ℝ) ^ y.card else 0) *
        (R * τ) ^ w.val.length := by
      refine sum_congr rfl fun y _ => ?_
      rw [Jet.eval, word_value]
      simp only [subset_compl_comm (s := w.val.toFinset) (t := y), mul_ite, ite_mul, mul_zero, zero_mul]
    _ = _ := by
      rw [← sum_mul, cube_weight]
      simp only [Finset.compl_eq_empty_iff, ite_mul, one_mul, zero_mul, cubeTensor]

private theorem cube_extract (g : Key Z D → ℝ)
    (hg : ∀ x : Finset Z, Jet.eval (R • (nodes Z τ x - nodes Z τ ∅)) ⬝ᵥ g =
      a * ∏ i : Z, nodes Z τ x i) :
    cubeTensor (R * τ) ⬝ᵥ g = a * τ ^ Fintype.card Z := by
  symm
  calc
    _ = ∑ y : Finset Z, (-1 : ℝ) ^ y.card *
        (Jet.eval (R • (nodes Z τ yᶜ - nodes Z τ ∅)) ⬝ᵥ g) := by
      symm
      rw [sum_eq_single_of_mem (∅ : Finset Z) (mem_univ _) (fun y _ hy => ?_)]
      · rw [hg]
        simp
      obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp hy
      have he : (∏ j : Z, nodes Z τ yᶜ j) = 0 :=
        prod_eq_zero (mem_univ i) (nodes_of_notMem (by simpa using hi))
      rw [hg, he, mul_zero, mul_zero]
    _ = _ := by
      simp only [dotProduct, nodes_empty, sub_zero, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      simp only [← mul_assoc, ← sum_mul, select_cube]

private theorem cube_energy {r : ℝ} (hr : 0 ≤ r) (hb : r ≤ 1) :
    en (cubeTensor r : Key Z D → ℝ) ≤
      (r ^ Fintype.card Z) ^ 2 * (Fintype.card (Key Z D) : ℝ) := by
  rw [en_sum]
  calc
    _ ≤ ∑ _w : Key Z D, (r ^ Fintype.card Z) ^ 2 := by
      refine sum_le_sum fun w _ => ?_
      unfold cubeTensor
      split
      · rename_i h
        have hw := List.toFinset_card_le w.val
        rw [h, card_univ] at hw
        exact pow_le_pow_left₀ (pow_nonneg hr _) (pow_le_pow_of_le_one hr hb hw) 2
      simp only [zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

theorem cube_lower (ht : 0 < τ) (hr : 0 < R) (hb : R * τ ≤ 1) (g : Key Z D → ℝ)
    (hg : ∀ x : Finset Z, Jet.eval (R • (nodes Z τ x - nodes Z τ ∅)) ⬝ᵥ g =
      a * ∏ i : Z, nodes Z τ x i) :
    a ^ 2 ≤ (R ^ Fintype.card Z) ^ 2 * (Fintype.card (Key Z D) : ℝ) * en g := by
  have he := (Angle.cs (cubeTensor (R * τ)) g).trans
    (mul_le_mul_of_nonneg_right (cube_energy (mul_pos hr ht).le hb) (en_nn g))
  rw [cube_extract g hg, mul_pow, mul_pow, mul_pow] at he
  apply le_of_mul_le_mul_left _ (show 0 < (τ ^ Fintype.card Z) ^ 2 by positivity)
  unfold en
  linarith only [he]

end LogRank.NilTest
