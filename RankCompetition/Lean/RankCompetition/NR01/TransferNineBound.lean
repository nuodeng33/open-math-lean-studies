module

public import RankCompetition.NR01.OddShadow

/-! The five-dimensional count at nine coordinates. Unlike
the ten-coordinate case, the lower-dimensional estimate
rules out dimensions below five on both sides. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b c : I → ℝ}

private theorem nine_low_counting {d j : ℕ} (hd : 1 ≤ d) (hu : d ≤ 3) (hj : j ≤ d) :
    1 ≤ contribution d 1 j := by
  interval_cases d <;> interval_cases j <;> decide

private theorem nine_four_counting {j : ℕ} (hj : j ≤ 4) :
    2 + contribution 4 1 j = contribution 4 2 j := by
  interval_cases j <;> decide

private theorem nine_five_counting {j : ℕ} (hj : j ≤ 5) :
    2 + 6 * contribution 5 1 j =
      2 * contribution 5 2 j + 12 * contribution 5 0 j := by
  interval_cases j <;> decide

theorem Generic.nine_low (hg : Generic W b) (hW : NoRay W)
    (hr : Fintype.card I = 9) (hd : finrank ℝ W ≤ 4) :
    Fintype.card (Points W b) ≤ 27 := by
  have h₁ := num_le W b 1
  rw [hr, Nat.choose_one_right] at h₁
  by_cases ht : finrank ℝ W = 0
  · exact hg.elementary_bound.trans (by rw [ht, Nat.choose_zero_right]; decide)
  by_cases h₃ : finrank ℝ W ≤ 3
  · obtain ⟨j,hj,hh⟩ := hg.counts hW rfl
    have hd' : 1 ≤ finrank ℝ W := by omega
    have he : ∑ _x : Points W b, 1 ≤ ∑ x, contribution (finrank ℝ W) 1 (j x) :=
      sum_le_sum fun x _ => nine_low_counting hd' h₃ (hj x)
    rw [sum_const, card_univ, smul_eq_mul, ← hh 1 hd'] at he
    omega
  have h₄ : finrank ℝ W = 4 := by omega
  obtain ⟨j,hj,hh⟩ := hg.counts hW h₄
  have he : ∑ x, (2 + contribution 4 1 (j x)) = ∑ x, contribution 4 2 (j x) :=
    sum_congr rfl fun x _ => nine_four_counting (hj x)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul,
    ← hh 1 (by decide), ← hh 2 (by decide)] at he
  have hi := incidence W b 1
  rw [hr] at hi
  norm_num at hi
  omega

theorem Generic.nine_count (hg : Generic W b) (hW : NoRay W)
    (hr : Fintype.card I = 9) (hd : finrank ℝ W = 5) :
    Fintype.card (Points W b) ≤ 30 ∧ (29 ≤ Fintype.card (Points W b) →
      Fintype.card (Points W b) = 30 ∧ num W b 2 = 36) := by
  obtain ⟨j,hj,hh⟩ := hg.counts hW hd
  have he : ∑ x, (2 + 6 * contribution 5 1 (j x)) =
      ∑ x, (2 * contribution 5 2 (j x) + 12 * contribution 5 0 (j x)) :=
    sum_congr rfl fun x _ => nine_five_counting (hj x)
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

structure FullNine (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) : Prop where
  dim : finrank ℝ W = 5
  size : Fintype.card (Points W b) = 30
  simple : ∀ x : Points W b, BasisSet W (active x.val)
  cover : ∀ S : Finset I, S.card ≤ 2 → ∃ x : Points W b, S ⊆ active x.val

theorem full_nine (hW : NoRay W) (hb : ∀ i, 0 < b i)
    (hr : Fintype.card I = 9) (hd : finrank ℝ W ≤ 5)
    (hsize : 29 ≤ Fintype.card (Points W b)) : FullNine W b := by
  obtain ⟨c,hc,hpos,hp⟩ := exists_generic W b hb
  obtain ⟨e,he⟩ := hp.embedding hc hpos
  have hv := hsize.trans (Fintype.card_le_of_embedding e)
  have hdim : finrank ℝ W = 5 := by
    by_contra ne
    have := hc.nine_low hW hr (by omega)
    omega
  obtain ⟨hmax,hpair⟩ := (hc.nine_count hW hr hdim).2 hv
  have hcov (S : Finset I) (hs : S.card ≤ 2) :
      ∃ x : Points W c, S ⊆ active x.val :=
    faces_cover (k := 2) (by rw [hr]; decide) (by rw [hr,hpair]; decide) hs
  have hs := hp.simple_if hc e he (fun S h => hcov S (by omega))
  refine ⟨hdim,(hp.same_size hc hpos hs).trans hmax,hs,?_⟩
  intro S hS
  obtain ⟨y,hy⟩ := hcov S hS
  obtain ⟨x,hx⟩ := hp.specialize hc y.property
  exact ⟨x,hy.trans hx⟩


theorem FullNine.card (hs : FullNine W b) (x : Points W b) :
    (active x.val).card = 5 := (hs.simple x).card.trans hs.dim

end RankCompetition.NR01.Odd.Slice

namespace RankCompetition.NR01.Odd.Pair

variable {n : ℕ} [NeZero n] (p : Pair n 9)

theorem at_least_five (hn : 29 ≤ n) : 5 ≤ finrank ℝ p.dir := by
  by_contra! h
  obtain ⟨c,hc,hp,hs⟩ := Slice.exists_generic p.dir p.base p.base_pos
  obtain ⟨e,_⟩ := hs.embedding hc hp
  have hl := (p.count_le (by omega)).trans (Fintype.card_le_of_embedding e)
  have hh := hc.nine_low (p.no_ray (by omega)) (Fintype.card_fin 9) (by omega)
  omega

theorem nine_full (hn : 29 ≤ n) : Slice.FullNine p.dir p.base := by
  have h := p.dimension_sum (by omega)
  have ht := p.flip.at_least_five hn
  exact Slice.full_nine (p.no_ray (by omega)) p.base_pos (Fintype.card_fin 9) (by omega)
    (hn.trans (p.count_le (by omega)))

end RankCompetition.NR01.Odd.Pair
