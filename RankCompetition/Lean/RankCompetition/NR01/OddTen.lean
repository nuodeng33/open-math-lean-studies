module

public import RankCompetition.NR01.OddBound

/-!
# A ten-coordinate lift, with no parity restriction

All orders at least 43 require eleven terms. At orders 41 and 42 the
smaller lift of a hypothetical ten-term factorization saturates the
five-dimensional vertex count even before perturbation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd

namespace Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b c : I → ℝ}

private theorem low_arithmetic {d j : ℕ} (hd : 1 ≤ d) (hu : d ≤ 3) (hj : j ≤ d) :
    1 ≤ contribution d 1 j := by
  interval_cases d <;> interval_cases j <;> decide

private theorem four_arithmetic {j : ℕ} (hj : j ≤ 4) :
    2 + contribution 4 1 j = contribution 4 2 j := by
  interval_cases j <;> decide

private theorem five_arithmetic {j : ℕ} (hj : j ≤ 5) :
    2 + 6 * contribution 5 1 j =
      2 * contribution 5 2 j + 12 * contribution 5 0 j := by
  interval_cases j <;> decide

theorem Generic.ten_low (hg : Generic W b) (hW : NoRay W)
    (hr : Fintype.card I = 10) (hd : finrank ℝ W ≤ 4) :
    Fintype.card (Points W b) ≤ 35 := by
  have h₁ := num_le W b 1
  rw [hr, Nat.choose_one_right] at h₁
  by_cases ht : finrank ℝ W = 0
  · exact hg.elementary_bound.trans (by rw [ht, Nat.choose_zero_right]; decide)
  by_cases h₃ : finrank ℝ W ≤ 3
  · obtain ⟨j,hj,hh⟩ := hg.counts hW rfl
    have hd' : 1 ≤ finrank ℝ W := by omega
    have he : ∑ _x : Points W b, 1 ≤ ∑ x, contribution (finrank ℝ W) 1 (j x) :=
      sum_le_sum fun x _ => low_arithmetic hd' h₃ (hj x)
    rw [sum_const, card_univ, smul_eq_mul, ← hh 1 hd'] at he
    omega
  have h₄ : finrank ℝ W = 4 := by omega
  obtain ⟨j,hj,hh⟩ := hg.counts hW h₄
  have he : ∑ x, (2 + contribution 4 1 (j x)) = ∑ x, contribution 4 2 (j x) :=
    sum_congr rfl fun x _ => four_arithmetic (hj x)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul,
    ← hh 1 (by decide), ← hh 2 (by decide)] at he
  have hi := incidence W b 1
  rw [hr] at hi
  norm_num at hi
  omega

theorem Generic.ten_count (hg : Generic W b) (hW : NoRay W)
    (hr : Fintype.card I = 10) (hd : finrank ℝ W = 5) :
    Fintype.card (Points W b) ≤ 42 ∧ (41 ≤ Fintype.card (Points W b) →
      Fintype.card (Points W b) = 42 ∧ num W b 2 = 45) := by
  obtain ⟨j,hj,hh⟩ := hg.counts hW hd
  have he : ∑ x, (2 + 6 * contribution 5 1 (j x)) =
      ∑ x, (2 * contribution 5 2 (j x) + 12 * contribution 5 0 (j x)) :=
    sum_congr rfl fun x _ => five_arithmetic (hj x)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum,
    sum_add_distrib, ← mul_sum, ← mul_sum, ← hh 1 (by decide), ← hh 2 (by decide),
    ← hh 0 (by decide)] at he
  have h₀ := num_le W b 0
  rw [Nat.choose_zero_right] at h₀
  have h₁ := num_le W b 1
  rw [hr, Nat.choose_one_right] at h₁
  have hi := incidence W b 1
  rw [hr] at hi
  norm_num at hi
  omega

theorem ten_bound (hW : NoRay W) (hb : ∀ i, 0 < b i) (hr : Fintype.card I = 10)
    (hd : finrank ℝ W ≤ 5) : Fintype.card (Points W b) ≤ 42 := by
  obtain ⟨c,hc,hp,ht⟩ := exists_generic W b hb
  obtain ⟨e,_⟩ := ht.embedding hc hp
  refine (Fintype.card_le_of_embedding e).trans ?_
  by_cases h : finrank ℝ W ≤ 4
  · exact (hc.ten_low hW hr h).trans (by decide)
  exact (hc.ten_count hW hr (by omega)).1

end Slice

namespace Pair

variable {n : ℕ} [NeZero n]

theorem smaller (p : Pair n 10) (h3 : 3 ≤ n) :
    ∃ q : Pair n 10, finrank ℝ q.dir ≤ 5 := by
  have h := p.dimension_sum h3
  by_cases he : finrank ℝ p.dir ≤ 5
  · exact ⟨p,he⟩
  exact ⟨p.flip, by omega⟩

theorem at_most_42 (p : Pair n 10) (h3 : 3 ≤ n) : n ≤ 42 := by
  obtain ⟨q,hq⟩ := p.smaller h3
  exact (q.count_le h3).trans (Slice.ten_bound (q.no_ray h3) q.base_pos
    (Fintype.card_fin 10) hq)

end Pair

theorem lower_eleven {n r : ℕ} (hn : 43 ≤ n)
    (h : Factors (slack n) r) : 11 ≤ r := by
  by_contra! ht
  let : NeZero n := ⟨by omega⟩
  obtain ⟨p⟩ := Pair.of_factors (by omega) (h.pad (s := 10) (by omega))
  have he := p.at_most_42 (by omega)
  omega

theorem exact_43_48 {n : ℕ} (hlo : 43 ≤ n) (hhi : n ≤ 48) : Exact n 11 := by
  have hu := upper n (by omega)
  rw [show prediction n = 11 by interval_cases n <;> decide] at hu
  exact ⟨hu, fun _ h => lower_eleven hlo h⟩

/-- The vertex-count baseline for eleven terms in either parity. -/
theorem lower_twelve {n r : ℕ} (hn : 78 ≤ n)
    (h : Factors (slack n) r) : 12 ≤ r := by
  by_contra! ht
  let : NeZero n := ⟨by omega⟩
  obtain ⟨p⟩ := Pair.of_factors (by omega) (h.pad (s := 11) (by omega))
  have hs := p.saturated (by omega)
  have hle := p.count_le (by omega)
  rw [hs.size] at hle
  omega

end RankCompetition.NR01.Odd
