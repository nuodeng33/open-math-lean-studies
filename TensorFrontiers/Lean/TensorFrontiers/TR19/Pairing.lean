module

public import TensorFrontiers.TR19.Pairing.Adjoin
public import TensorFrontiers.TR19.Pairing.Remove
public import TensorFrontiers.TR19.OddCriterion
public import TensorFrontiers.TR19.Extension

/-! Sharp fourth-order odd-square ratios using a pair of arguments of a common multiplication. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q : ℕ}

namespace Pairing

theorem swap (ha : 0 < a) (hk : 0 < k) (hp : 0 < p) :
    tau ![a,k,p,p] = tau ![k,a,p,p] := by
  have h : ModePermutation ![a,k,p,p] ![k,a,p,p] := by
    refine ⟨Equiv.swap 0 1, ?_⟩
    intro i
    fin_cases i <;> rfl
  exact h.tau_eq (prepend_pos ha (Square.dims_pos hk hp))

theorem factor (a k p : ℕ) :
    1 / Real.sqrt (a * (k * (p - 1 : ℝ) + 1)) =
      (1 / Real.sqrt (k * (p - 1 : ℝ) + 1)) / Real.sqrt a := by
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

end Pairing

/-- Slice lower bound, valid without ordering the two leading dimensions. -/
theorem tau_odd_pair_lower (a k p : ℕ) (ha : 0 < a) (hk : 0 < k) (hp : Odd p) :
    1 / Real.sqrt (a * (k * (p - 1 : ℝ) + 1)) ≤ tau ![a,k,p,p] := by
  rw [Pairing.factor]
  exact (div_le_div_of_nonneg_right (tau_odd_lower k p hk hp) (Real.sqrt_nonneg _)).trans
    (tau_prepend_lower a ![k,p,p] ha (Square.dims_pos hk hp.pos))

/-- The first variable occupies any coordinate subspace of the second.
No orthogonal multiplication from dimension a into k is required. -/
theorem tau_odd_pair_of_neighbor (a k p : ℕ) (ha : 0 < a) (hak : a ≤ k) (hp : Odd p)
    (h : OrthMul k (p - 1) ∨ OrthMul k (p + 1)) :
    tau ![a,k,p,p] = 1 / Real.sqrt (a * (k * (p - 1 : ℝ) + 1)) := by
  have hk := lt_of_lt_of_le ha hak
  have hw : Pairing.Witness k k p :=
    h.elim (Pairing.witness_of_pred hp.pos) Pairing.witness_of_succ
  exact le_antisymm ((hw.restrict hak).upper ha hk hp.pos) (tau_odd_pair_lower a k p ha hk hp)

theorem tau_odd_pair_of_hrAdmissible (a k p : ℕ) (ha : 0 < a) (hak : a ≤ k)
    (hp : Odd p) (h : HRAdmissible k (p - 1) ∨ HRAdmissible k (p + 1)) :
    tau ![a,k,p,p] = 1 / Real.sqrt (a * (k * (p - 1 : ℝ) + 1)) :=
  tau_odd_pair_of_neighbor a k p ha hak hp
    (h.imp (orthMul_of_hrAdmissible _ _) (orthMul_of_hrAdmissible _ _))

theorem tau_odd_pair_of_le_max_rho (a k p : ℕ) (ha : 0 < a) (hak : a ≤ k)
    (hp : Odd p) (h : k ≤ max (rho (p - 1)) (rho (p + 1))) :
    tau ![a,k,p,p] = 1 / Real.sqrt (a * (k * (p - 1 : ℝ) + 1)) := by
  have hk := lt_of_lt_of_le ha hak
  exact tau_odd_pair_of_hrAdmissible a k p ha hak hp
    ((tau_odd_iff_neighbor k p hk hp).mp (tau_odd_of_le_max_rho k p hk hp h))

/-- Exact criterion, including necessity of the ordering for this particular
unsymmetrized numerical bound. -/
theorem tau_odd_pair_sharp_iff (a k p : ℕ) (ha : 0 < a) (hk : 0 < k)
    (hp : Odd p) (hp2 : 2 ≤ p) :
    tau ![a,k,p,p] = 1 / Real.sqrt (a * (k * (p - 1 : ℝ) + 1)) ↔
      a ≤ k ∧ k ≤ max (rho (p - 1)) (rho (p + 1)) := by
  refine ⟨fun ht => ?_, fun h => tau_odd_pair_of_le_max_rho a k p ha h.1 hp h.2⟩
  constructor
  · by_contra! hka
    have hpos := mul_pos (Nat.cast_pos.mpr hk : (0:ℝ) < k) (limit_pos a hp.pos)
    have hlt : k * (a * (p - 1 : ℝ) + 1) < a * (k * (p - 1 : ℝ) + 1) := by
      have h : (k : ℝ) < a := by exact_mod_cast hka
      linarith
    have hmono := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hpos)
      (Real.sqrt_lt_sqrt hpos.le hlt)
    rw [← ht, Pairing.swap ha hk hp.pos] at hmono
    exact hmono.not_ge (tau_odd_pair_lower k a p hk ha hp)
  · apply (tau_odd_sharp_iff k p hk hp hp2).mp
    apply le_antisymm _ (tau_odd_lower k p hk hp)
    have hs := tau_prepend_lower a ![k,p,p] ha (Square.dims_pos hk hp.pos)
    rw [Pairing.factor] at ht
    exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < Real.sqrt a)).mp (hs.trans_eq ht)

theorem tau_odd_pair_strict (a k p : ℕ) (ha : 0 < a) (hk : 0 < k)
    (hp : Odd p) (hp2 : 2 ≤ p) (h : k < a ∨ max (rho (p-1)) (rho (p+1)) < k) :
    1 / Real.sqrt (a * (k * (p - 1 : ℝ) + 1)) < tau ![a,k,p,p] := by
  refine lt_of_le_of_ne (tau_odd_pair_lower a k p ha hk hp) ?_
  intro ht
  have hc := (tau_odd_pair_sharp_iff a k p ha hk hp hp2).mp ht.symm
  omega

/-- Symmetric form of the fourth-order bound. -/
theorem tau_odd_pair_min_lower (a k p : ℕ) (ha : 0 < a) (hk : 0 < k) (hp : Odd p) :
    1 / Real.sqrt (a * k * (p - 1 : ℝ) + (min a k : ℕ)) ≤ tau ![a,k,p,p] := by
  rcases le_total a k with h|h
  · rw [min_eq_left h, show a * k * (p - 1 : ℝ) + a = a * (k * (p - 1 : ℝ) + 1) by ring]
    exact tau_odd_pair_lower a k p ha hk hp
  · rw [min_eq_right h, show a * k * (p - 1 : ℝ) + k = k * (a * (p - 1 : ℝ) + 1) by ring,
      Pairing.swap ha hk hp.pos]
    exact tau_odd_pair_lower k a p hk ha hp

/-- After permuting the two leading modes, the larger one determines
sharpness, regardless of the smaller one. -/
theorem tau_odd_pair_min_iff (a k p : ℕ) (ha : 0 < a) (hk : 0 < k)
    (hp : Odd p) (hp2 : 2 ≤ p) :
    tau ![a,k,p,p] = 1 / Real.sqrt (a * k * (p - 1 : ℝ) + (min a k : ℕ)) ↔
      max a k ≤ max (rho (p-1)) (rho (p+1)) := by
  rcases le_total a k with h|h
  · rw [min_eq_left h, max_eq_right h,
      show a * k * (p - 1 : ℝ) + a = a * (k * (p - 1 : ℝ) + 1) by ring,
      tau_odd_pair_sharp_iff a k p ha hk hp hp2, and_iff_right h]
  · rw [min_eq_right h, max_eq_left h,
      show a * k * (p - 1 : ℝ) + k = k * (a * (p - 1 : ℝ) + 1) by ring,
      Pairing.swap ha hk hp.pos, tau_odd_pair_sharp_iff k a p hk ha hp hp2, and_iff_right h]

/-- Retain both directions of the paired criterion after extra modes
acting on either of the two paired dimensions. -/
theorem tau_odd_pair_prefix_iff (L : List ℕ) (a k p : ℕ)
    (ha : 0 < a) (hk : 0 < k) (hp : Odd p) (hp2 : 2 ≤ p)
    (hL : ∀ b ∈ L, 0 < b ∧ b ≤ max (rho a) (rho k)) :
    tau (prependMany L ![a,k,p,p]) =
      1 / Real.sqrt ((L.prod : ℝ) * (a * k * (p - 1 : ℝ) + (min a k : ℕ))) ↔
      max a k ≤ max (rho (p-1)) (rho (p+1)) := by
  have hh : ∀ b ∈ L, 0 < b ∧ ∃ i, b ≤ rho (![a,k,p,p] i) := by
    intro b hb
    obtain ⟨hb',h⟩ := hL b hb
    refine ⟨hb',?_⟩
    exact (le_max_iff.mp h).elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
  have hpos : 0 < L.prod := List.prod_pos fun b hb => (hL b hb).1
  have hr : Real.sqrt (L.prod : ℝ) ≠ 0 := by positivity
  have hs (x : ℝ) :
      1 / Real.sqrt ((L.prod : ℝ) * x) = 1 / Real.sqrt x / Real.sqrt (L.prod : ℝ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    ring
  rw [tau_prefix_of_le_rho _ (prepend_pos ha (Square.dims_pos hk hp.pos)) L hh,
    hs, div_left_inj₀ hr, tau_odd_pair_min_iff a k p ha hk hp hp2]

/-- The four-way ternary case is outside the dimension-three
Hurwitz–Radon extension rule. -/
theorem tau_three_fourth :
    tau ![3,3,3,3] = 1 / Real.sqrt 21 := by
  have h := tau_odd_pair_of_hrAdmissible 3 3 3 (by decide) (by decide)
    (by decide) (Or.inr (by unfold HRAdmissible; decide))
  norm_num at h
  simpa only [one_div] using h

theorem tau_five_five_seven_seven :
    tau ![5,5,7,7] = 1 / Real.sqrt 155 := by
  have h := tau_odd_pair_of_hrAdmissible 5 5 7 (by decide) (by decide)
    (by decide) (Or.inr (by unfold HRAdmissible; decide))
  norm_num at h
  simpa only [one_div] using h

theorem tau_seven_fourth :
    tau ![7,7,7,7] = 1 / Real.sqrt 301 := by
  have h := tau_odd_pair_of_hrAdmissible 7 7 7 (by decide) (by decide)
    (by decide) (Or.inr (by unfold HRAdmissible; decide))
  norm_num at h
  simpa only [one_div] using h

theorem tau_five_fourth_strict :
    1 / Real.sqrt 105 < tau ![5,5,5,5] := by
  have h₁ : rho (5 - 1) < 5 :=
    lt_of_not_ge (fun h => (show ¬HRAdmissible 5 (5 - 1) by unfold HRAdmissible; decide)
      ((hrAdmissible_iff _ _ (by decide : 0 < 5 - 1)).mpr h))
  have h₂ : rho (5 + 1) < 5 :=
    lt_of_not_ge (fun h => (show ¬HRAdmissible 5 (5 + 1) by unfold HRAdmissible; decide)
      ((hrAdmissible_iff _ _ (by decide : 0 < 5 + 1)).mpr h))
  have h := tau_odd_pair_strict 5 5 5 (by decide) (by decide)
    (by decide) (by decide) (Or.inr (max_lt h₁ h₂))
  norm_num at h
  simpa only [one_div] using h

end TensorFrontiers.TR19
