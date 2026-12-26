module

public import RankCompetition.NR01.OddCounts

/-!
# Eleven coordinate inequalities

The upper bound 77 and its equality conditions are obtained by the two
interval counts and the pair-to-triple incidence inequality. The translation
argument then removes the genericity assumption.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical
namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

theorem Generic.elementary_bound (hg : Generic W b) :
    Fintype.card (Points W b) ≤ (Fintype.card I).choose (finrank ℝ W) := by
  let s := (univ : Finset I).powersetCard (finrank ℝ W)
  have h (x : Points W b) : active x.val ∈ s :=
    mem_powersetCard.mpr ⟨subset_univ _, (hg.basis x.property).card⟩
  have he := Fintype.card_le_of_injective
    (fun x : Points W b => (⟨active x.val, h x⟩ : s))
    (fun _ _ e => active_injective W b (congrArg Subtype.val e))
  simpa only [s, Fintype.card_coe, card_powersetCard, card_univ] using he

private theorem arithmetic_three_four {d j : ℕ} (h₃ : 3 ≤ d) (h₄ : d ≤ 4) (h : j ≤ d) :
    2 ≤ contribution d 2 j := by
  interval_cases d <;> interval_cases j <;> decide

private theorem arithmetic_five {j : ℕ} (h : j ≤ 5) :
    2 + 6 * contribution 5 1 j =
      2 * contribution 5 2 j + 12 * contribution 5 0 j := by
  interval_cases j <;> decide

private theorem arithmetic_six {j : ℕ} (h : j ≤ 6) :
    2 + 2 * contribution 6 2 j = contribution 6 3 j + 2 * contribution 6 1 j := by
  interval_cases j <;> decide

theorem Generic.small_bound (hg : Generic W b) (hW : NoRay W)
    (hr : Fintype.card I = 11) (hd : finrank ℝ W ≤ 5) :
    Fintype.card (Points W b) ≤ 56 := by
  by_cases hlow : finrank ℝ W ≤ 2
  · refine hg.elementary_bound.trans ?_
    rw [hr]
    generalize finrank ℝ W = j at *
    interval_cases j <;> decide
  have f₂ := num_le W b 2
  rw [hr, show Nat.choose 11 2 = 55 by decide] at f₂
  by_cases h₄ : finrank ℝ W ≤ 4
  · obtain ⟨j,hj,hh⟩ := hg.counts hW rfl
    have h₃ : 3 ≤ finrank ℝ W := by omega
    have he : ∑ _x : Points W b, 2 ≤ ∑ x, contribution (finrank ℝ W) 2 (j x) :=
      sum_le_sum fun x _ => arithmetic_three_four h₃ h₄ (hj x)
    rw [sum_const, card_univ, smul_eq_mul, ← hh 2 (by omega)] at he
    omega
  have h₅ : finrank ℝ W = 5 := by omega
  obtain ⟨j, hj, hh⟩ := hg.counts hW h₅
  have he : ∑ x, (2 + 6 * contribution 5 1 (j x)) =
      ∑ x, (2 * contribution 5 2 (j x) + 12 * contribution 5 0 (j x)) :=
    sum_congr rfl fun x _ => arithmetic_five (hj x)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum,
    sum_add_distrib, ← mul_sum, ← mul_sum, ← hh 1 (by decide), ← hh 2 (by decide),
    ← hh 0 (by decide)] at he
  have f₀ := num_le W b 0
  rw [Nat.choose_zero_right] at f₀
  have f₁ := num_le W b 1
  rw [hr, Nat.choose_one_right] at f₁
  have inc := incidence W b 1
  rw [hr] at inc
  norm_num at inc
  omega

theorem Generic.six_count (hg : Generic W b) (hW : NoRay W)
    (hd : finrank ℝ W = 6) :
    Fintype.card (Points W b) + 2 * num W b 2 = num W b 3 + 2 * num W b 1 := by
  obtain ⟨j, hj, hh⟩ := hg.counts hW hd
  have he : ∑ x, (2 + 2 * contribution 6 2 (j x)) =
      ∑ x, (contribution 6 3 (j x) + 2 * contribution 6 1 (j x)) :=
    sum_congr rfl fun x _ => arithmetic_six (hj x)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum,
    sum_add_distrib, ← mul_sum, ← hh 1 (by decide), ← hh 2 (by decide),
    ← hh 3 (by decide)] at he
  omega

theorem Generic.six_bound (hg : Generic W b) (hW : NoRay W)
    (hr : Fintype.card I = 11) (hd : finrank ℝ W = 6) :
    Fintype.card (Points W b) ≤ 77 ∧
      (77 ≤ Fintype.card (Points W b) → num W b 3 = 165) := by
  have h := hg.six_count hW hd
  have h₁ := num_le W b 1
  rw [hr, Nat.choose_one_right] at h₁
  have h₂ := num_le W b 2
  rw [hr, show Nat.choose 11 2 = 55 by decide] at h₂
  have inc := incidence W b 2
  rw [hr] at inc
  norm_num at inc
  omega

structure Saturated (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) : Prop where
  dim : finrank ℝ W = 6
  size : Fintype.card (Points W b) = 77
  simple : ∀ x : Points W b, BasisSet W (active x.val)
  cover : ∀ S : Finset I, S.card ≤ 3 → ∃ x : Points W b, S ⊆ active x.val

theorem saturation (hW : NoRay W) (hb : ∀ i, 0 < b i)
    (hr : Fintype.card I = 11) (hd : finrank ℝ W ≤ 6)
    (hsize : 77 ≤ Fintype.card (Points W b)) : Saturated W b := by
  obtain ⟨c, hc, hp, hs⟩ := exists_generic W b hb
  obtain ⟨e, he⟩ := hs.embedding hc hp
  have hle := Fintype.card_le_of_embedding e
  have hec := hsize.trans hle
  have hdim : finrank ℝ W = 6 := by
    by_contra ne
    have := hc.small_bound hW hr (by omega)
    omega
  obtain ⟨hmax, hfull⟩ := hc.six_bound hW hr hdim
  have hcard : Fintype.card (Points W b) = 77 := by omega
  have hsur : Function.Surjective e :=
    ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, by omega⟩).2
  have hcov (S : Finset I) (hS : S.card ≤ 3) :
      ∃ x : Points W c, S ⊆ active x.val := by
    obtain ⟨T, hst, _, ht⟩ := exists_subsuperset_card_eq
      (subset_univ S) hS (by rw [card_univ, hr]; decide)
    obtain ⟨x,hx⟩ := faces_full (W := W) (b := c)
      (k := 3) (by rw [hr, hfull hec]; decide) ht
    exact ⟨x, hst.trans hx⟩
  have same (x : Points W b) : active x.val = active (e x).val := by
    refine Subset.antisymm ?_ (he x)
    intro i hi
    obtain ⟨y, hy⟩ := hcov {i} (by simp)
    obtain ⟨z, hz, hzx⟩ := hs.local_lift hc x.property y.property.1
      (singleton_subset_iff.mpr hi) hy
    obtain ⟨u, hu⟩ := hsur z
    subst z
    have hsub := he u
    have hux : u = x := Subtype.ext ((e u).property.2.unique
      u.property.1.1 x.property.1.1 fun _ hj =>
        (mem_active.mp (hsub hj)).trans (mem_active.mp (hzx hj)).symm)
    subst u
    exact singleton_subset_iff.mp hz
  refine ⟨hdim, hcard, ?_, ?_⟩
  · intro x
    rw [same x]
    exact hc.basis (e x).property
  · intro S hS
    obtain ⟨y, hy⟩ := hcov S hS
    obtain ⟨x, rfl⟩ := hsur y
    exact ⟨x, hy.trans (he x)⟩

theorem Saturated.card (h : Saturated W b) (x : Points W b) :
    (active x.val).card = 6 := (h.simple x).card.trans h.dim

end RankCompetition.NR01.Odd.Slice
