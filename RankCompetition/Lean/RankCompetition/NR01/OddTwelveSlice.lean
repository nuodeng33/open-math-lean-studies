module

public import RankCompetition.NR01.OddTwelve

/-!
# The two slices near 112 vertices
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

theorem Generic.twelve_low (hg : Generic W b) (hW : NoRay W)
    (hr : Fintype.card I = 12) (hd : finrank ℝ W ≤ 5) :
    Fintype.card (Points W b) ≤ 72 := by
  by_cases hlow : finrank ℝ W ≤ 2
  · refine hg.elementary_bound.trans ?_
    rw [hr]
    generalize finrank ℝ W = j at *
    interval_cases j <;> decide
  have h₂ := num_le W b 2
  rw [hr,show Nat.choose 12 2 = 66 by decide] at h₂
  by_cases h₄ : finrank ℝ W ≤ 4
  · obtain ⟨j,hj,hh⟩ := hg.counts hW rfl
    have h₃ : 3 ≤ finrank ℝ W := by omega
    have aux {d k : ℕ} (ha : 3 ≤ d) (hb : d ≤ 4) (hc : k ≤ d) :
        2 ≤ contribution d 2 k := by interval_cases d <;> interval_cases k <;> decide
    have he : ∑ _x : Points W b, 2 ≤ ∑ x, contribution (finrank ℝ W) 2 (j x) :=
      sum_le_sum fun x _ => aux h₃ h₄ (hj x)
    rw [sum_const, card_univ, smul_eq_mul, ← hh 2 (by omega)] at he
    omega
  have h₅ : finrank ℝ W = 5 := by omega
  obtain ⟨j,hj,hh⟩ := hg.counts hW h₅
  have aux {l : ℕ} (hl : l ≤ 5) :
      2 + 6 * contribution 5 1 l = 2 * contribution 5 2 l + 12 * contribution 5 0 l := by
    interval_cases l <;> decide
  have he : ∑ x, (2 + 6 * contribution 5 1 (j x)) =
      ∑ x, (2 * contribution 5 2 (j x) + 12 * contribution 5 0 (j x)) :=
    sum_congr rfl fun x _ => aux (hj x)
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum,
    sum_add_distrib, ← mul_sum, ← mul_sum, ← hh 1 (by decide), ← hh 2 (by decide),
    ← hh 0 (by decide)] at he
  have h₀ := num_le W b 0
  rw [Nat.choose_zero_right] at h₀
  have h₁ := num_le W b 1
  rw [hr,Nat.choose_one_right] at h₁
  have hi := incidence W b 1
  rw [hr] at hi
  norm_num at hi
  omega

theorem twelve_dim (hW : NoRay W) (hb : ∀ i, 0 < b i)
    (hr : Fintype.card I = 12) (hv : 111 ≤ Fintype.card (Points W b)) :
    6 ≤ finrank ℝ W := by
  obtain ⟨c,hc,hpos,hp⟩ := exists_generic W b hb
  obtain ⟨e,_⟩ := hp.embedding hc hpos
  have h := hv.trans (Fintype.card_le_of_embedding e)
  by_contra! hn
  have := hc.twelve_low hW hr (by omega)
  omega

theorem twelve_six (hW : NoRay W) (hb : ∀ i, 0 < b i) (hr : Fintype.card I = 12)
    (hd : finrank ℝ W = 6) (hv : 111 ≤ Fintype.card (Points W b)) :
    Fintype.card (Points W b) ≤ 112 ∧ ∀ x : Points W b, (active x.val).card = 6 := by
  obtain ⟨c,hc,hpos,hp⟩ := exists_generic W b hb
  obtain ⟨e,he⟩ := hp.embedding hc hpos
  have hl := Fintype.card_le_of_embedding e
  obtain ⟨hmax, hpairs⟩ := hc.six_near hW hr hd (hv.trans hl)
  have hs := hp.simple_if hc e he fun S h =>
    faces_cover (k := 2) (by rw [hr]; decide) (by rw [hr,hpairs]; decide) (by omega)
  exact ⟨hl.trans hmax, fun x => (hs x).card.trans hd⟩

theorem twelve_seven (hW : NoRay W) (hb : ∀ i, 0 < b i) (hr : Fintype.card I = 12)
    (hd : finrank ℝ W = 7) (hv : 111 ≤ Fintype.card (Points W b)) :
    Fintype.card (Points W b) = 112 ∧ Rich W b := by
  obtain ⟨c,hc,hpos,hp⟩ := exists_generic W b hb
  obtain ⟨e,he⟩ := hp.embedding hc hpos
  have hl := Fintype.card_le_of_embedding e
  obtain ⟨hmax,hpairs,htr⟩ := hc.seven_full hW hr hd (hv.trans hl)
  have hs := hp.simple_if hc e he fun S h =>
    faces_cover (k := 2) (by rw [hr]; decide) (by rw [hr,hpairs]; decide) (by omega)
  refine ⟨(hp.same_size hc hpos hs).trans hmax,by rw [hd]; decide,
    by rw [hr,hd],hs,?_⟩
  intro U T hu _ ht
  have hex : ∃ i, i ∉ U := by
    by_contra! hn
    have heq := eq_univ_iff_forall.mpr hn
    rw [heq,card_univ,hr,hd] at hu
    contradiction
  obtain ⟨j,hj⟩ := hex
  have hsize : (insert j T).card ≤ 3 := (card_insert_le _ _).trans (by omega)
  obtain ⟨y,hy⟩ := faces_cover (W := W) (b := c) (k := 3)
    (by rw [hr]; decide) (by rw [hr,htr]; decide) hsize
  obtain ⟨z,hz⟩ := hp.specialize hc y.property
  exact ⟨j,hj,z,hy.trans hz⟩

end RankCompetition.NR01.Odd.Slice
